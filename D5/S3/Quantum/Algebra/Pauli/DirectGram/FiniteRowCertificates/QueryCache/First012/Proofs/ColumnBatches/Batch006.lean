/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First012/Proofs/ColumnBatches/Batch006.coefficient_0768_0041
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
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

theorem coefficient_0768_0041 :
    rowColumnCheck integerGrams directData pair0768 41 = true :=
  row_decoded_column integerGrams directData pair0768 pair0041 41 pair_query0041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair0041 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair0041 12 42 0 41 0 0 0 0 0 pair_query0768.permutations pair_query0041.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair0041 768 41 5 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query0041 holo_map005 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 41
    42 64 1 10 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0804 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0437 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 41 0 42 69 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query0042 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 0 41 12 69 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2814 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 0 12 64 1 27 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2855 ordered_query0012 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_0295 :
    rowColumnCheck integerGrams directData pair0768 295 = true :=
  row_decoded_column integerGrams directData pair0768 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair0295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair0295 12 42 4 37 0 0 0 0 0 pair_query0768.permutations pair_query0295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair0295 768 295 5 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query0295 holo_map005 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 37
    42 68 1 30 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1207 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 37 4 42 65 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0841 ordered_query0310 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 4 37 12 65 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2818 ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 4 12 68 1 17 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2851 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_0358 :
    rowColumnCheck integerGrams directData pair0768 358 = true :=
  row_decoded_column integerGrams directData pair0768 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair0358 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair0358 12 42 5 38 0 0 0 0 0 pair_query0768.permutations pair_query0358.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair0358 768 358 5 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query0358 holo_map005 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 38
    42 76 2 24 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0809 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 38 5 42 73 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0842 ordered_query0377 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0024
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 5 38 12 73 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2819 ordered_query2558 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 5 12 76 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0347 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_0420 :
    rowColumnCheck integerGrams directData pair0768 420 = true :=
  row_decoded_column integerGrams directData pair0768 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair0420 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair0420 12 42 6 39 0 0 0 0 0 pair_query0768.permutations pair_query0420.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair0420 768 420 5 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query0420 holo_map005 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 6 39
    42 204 2 24 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0810 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 39 6 42 201 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query0444 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 6 39 12 201 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2820 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 6 12 204 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0414
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_0481 :
    rowColumnCheck integerGrams directData pair0768 481 = true :=
  row_decoded_column integerGrams directData pair0768 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair0481 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair0481 12 42 7 40 0 0 0 0 0 pair_query0768.permutations pair_query0481.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair0481 768 481 5 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query0481 holo_map005 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 7 40
    42 196 2 24 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0811 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0677 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 40 7 42 193 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0844 ordered_query0511 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 7 40 12 193 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2821 ordered_query2692 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 7 12 196 2 14 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0481
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_0543 :
    rowColumnCheck integerGrams directData pair0768 543 = true :=
  row_decoded_column integerGrams directData pair0768 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair0543 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0768 pair0543 12 42 8 43 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0768.permutations
    pair_query0543.permutations (row_hnum_of_cached_queries integerGrams directData pair0768 pair0543 768 543 5 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0768
    pair_query0543 holo_map005 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 43 42 4 1 30 37 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0812 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    43 8 42 1 1 6 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0847 ordered_query0578 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 8 43 12 1 1 15 16 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query2822 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0616 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 43 8 12 4 1 27 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2857 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1100 (by decide +kernel) )) scalar030_02)

theorem coefficient_0768_0768 :
    rowColumnCheck integerGrams directData pair0768 768 = true :=
  row_decoded_column integerGrams directData pair0768 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair0768 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0768 pair0768 12 42 12 42 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0768.permutations
    pair_query0768.permutations (row_hnum_of_cached_queries integerGrams directData pair0768 pair0768 768 768 5 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0768
    pair_query0768 holo_map005 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 42 42 0 0 12 42 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0846 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 42 12 42 5 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0846 ordered_query0846 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 12 42 12 5 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2826 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    42 12 12 0 0 42 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2856 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2826 (by decide +kernel) )) scalar047_03)

theorem coefficient_0768_1174 :
    rowColumnCheck integerGrams directData pair0768 1174 = true :=
  row_decoded_column integerGrams directData pair0768 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair1174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair1174 12 42 20 44 0 0 0 0 0 pair_query0768.permutations pair_query1174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair1174 768 1174 5 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query1174 holo_map005 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 20
    44 42 70 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 44 20 42 67 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0848 ordered_query1382 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 20 44 12 67 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2834 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 20 12 70 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2858 ordered_query1352 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_1476 :
    rowColumnCheck integerGrams directData pair0768 1476 = true :=
  row_decoded_column integerGrams directData pair0768 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair1476 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair1476 12 42 27 45 0 0 0 0 0 pair_query0768.permutations pair_query1476.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair1476 768 1476 5 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query1476 holo_map005 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 27
    45 42 102 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0831 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 45 27 42 99 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0849 ordered_query1851 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 27 45 12 99 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2841 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 27 12 102 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2859 ordered_query1821
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_1729 :
    rowColumnCheck integerGrams directData pair0768 1729 = true :=
  row_decoded_column integerGrams directData pair0768 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair1729 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair1729 12 42 34 46 0 0 0 0 0 pair_query0768.permutations pair_query1729.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair1729 768 1729 5 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query1729 holo_map005 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 34
    46 42 100 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0838 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 46 34 42 97 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0850 ordered_query2320 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 34 46 12 97 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2848 ordered_query3094
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 46 34 12 100 2 5 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2860 ordered_query2290 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_2082 :
    rowColumnCheck integerGrams directData pair0768 2082 = true :=
  row_decoded_column integerGrams directData pair0768 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair2082 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0768 pair2082 12 42 47 61 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0768.permutations
    pair_query2082.permutations (row_hnum_of_cached_queries integerGrams directData pair0768 pair2082 768 2082 5 2 9 10 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0768
    pair_query2082 holo_map005 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 61 42 81 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0851 ordered_query4129 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    61 47 42 84 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0865 ordered_query3191 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 47 61 12 84 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2861 ordered_query4099 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 61 47 12 81 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2875 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_00)

theorem coefficient_0768_2148 :
    rowColumnCheck integerGrams directData pair0768 2148 = true :=
  row_decoded_column integerGrams directData pair0768 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair2148 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768
    pair2148 12 42 51 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0768.permutations pair_query2148.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0768 pair2148 768 2148 5 2 9 11 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0768 pair_query2148 holo_map005
    holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 51 57 42 85 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0855 ordered_query3861 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 57 51 42 80 2 1 23 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0861 ordered_query3459 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 51 57 12 80 2 26 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2865
    ordered_query3831 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 51 12 85 2 21 18
    28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2871 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0768_2169 :
    rowColumnCheck integerGrams directData pair0768 2169 = true :=
  row_decoded_column integerGrams directData pair0768 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair2169 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair2169 12 42 52 63 0 0 0 0 0 pair_query0768.permutations pair_query2169.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair2169 768 2169 5 2 9 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query2169 holo_map005 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52
    63 42 21 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query4263 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 52 42 16 1 6 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 52 63 12 16 1 35 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2866 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 63 52 12 21 2 22 18 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2877 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0768_2182 :
    rowColumnCheck integerGrams directData pair0768 2182 = true :=
  row_decoded_column integerGrams directData pair0768 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0768 pair2182 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0768 pair2182 12 42 53 62 0 0 0 0 0 pair_query0768.permutations pair_query2182.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0768 pair2182 768 2182 5 2 9 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0768 pair_query2182 holo_map005 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    62 42 17 1 6 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query4196 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 53 42 20 2 9 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query3593 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 53 62 12 20 2 26 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2867 ordered_query4166
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 62 53 12 17 1 25 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2876 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1016 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_0037 :
    rowColumnCheck integerGrams directData pair0769 37 = true :=
  row_decoded_column integerGrams directData pair0769 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair0037 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0769 pair0037 12 43 0 37 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0769.permutations
    pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData pair0769 pair0037 769 37 1 1 6 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0769
    pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 37 43 64 1 10 7 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0804 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    37 0 43 65 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0841 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 0 37 12 65 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2881
    ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 0 12 64 1 17 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2918 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0680
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0769_0104 :
    rowColumnCheck integerGrams directData pair0769 104 = true :=
  row_decoded_column integerGrams directData pair0769 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair0104 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769
    pair0104 12 43 1 38 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0769.permutations pair_query0104.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0769 pair0104 769 104 1 1 6 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0769 pair_query0104 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 1 38 43 72 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0805 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 38 1 43 73 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0842 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 1 38 12 73 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2882 ordered_query2558 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 1 12 72 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0079 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0769_0170 :
    rowColumnCheck integerGrams directData pair0769 170 = true :=
  row_decoded_column integerGrams directData pair0769 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair0170 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769
    pair0170 12 43 2 39 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0769.permutations pair_query0170.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0769 pair0170 769 170 1 1 6 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0769 pair_query0170 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 39 43 200 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0806 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 39 2 43 201 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0843 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 2 39 12 201 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2883 ordered_query2625 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 2 12 200 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2920 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0769_0235 :
    rowColumnCheck integerGrams directData pair0769 235 = true :=
  row_decoded_column integerGrams directData pair0769 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair0235 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769
    pair0235 12 43 3 40 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0769.permutations pair_query0235.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0769 pair0235 769 235 1 1 6 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0769 pair_query0235 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 40 43 192 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0807 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 40 3 43 193 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0844 ordered_query0244 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 3 40 12 193 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2884 ordered_query2692 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 3 12 192 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2921 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_0769_0299 :
    rowColumnCheck integerGrams directData pair0769 299 = true :=
  row_decoded_column integerGrams directData pair0769 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair0299 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0769 pair0299 12 43 4 41 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0769.permutations
    pair_query0299.permutations (row_hnum_of_cached_queries integerGrams directData pair0769 pair0299 769 299 1 1 6 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0769
    pair_query0299 holo_map001 holo_dim1 holo_nums1 entry_holo1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 41 43 68 1 30 27 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0808 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 41 4 43 69 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0845 ordered_query0311 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 41 12 69 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2885 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 41 4 12 68 1 37 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2922 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1500 (by decide +kernel) )) scalar057_01)

theorem coefficient_0769_0542 :
    rowColumnCheck integerGrams directData pair0769 542 = true :=
  row_decoded_column integerGrams directData pair0769 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair0542 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0769 pair0542 12 43 8 42 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0769.permutations
    pair_query0542.permutations (row_hnum_of_cached_queries integerGrams directData pair0769 pair0542 769 542 1 1 6 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0769
    pair_query0542 holo_map001 holo_dim1 holo_nums1 entry_holo1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 42 43 4 1 30 27 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0812 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    42 8 43 5 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0846 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 8 42 12 5 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2889
    ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 8 12 4 1 37 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2923 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1500
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0769_0769 :
    rowColumnCheck integerGrams directData pair0769 769 = true :=
  row_decoded_column integerGrams directData pair0769 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair0769 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0769 pair0769 12 43 12 43 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0769.permutations
    pair_query0769.permutations (row_hnum_of_cached_queries integerGrams directData pair0769 pair0769 769 769 1 1 6 6 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0769
    pair_query0769 holo_map001 holo_dim1 holo_nums1 entry_holo1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 43 43 0 0 12 43 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0847 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 43 12 43 1 1 6 6 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0847 ordered_query0847 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 12 43 12 1 1 16 16 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2893 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0656 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 43 12 12 0 0 43 12 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2924 ordered_query0816
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2893 (by decide +kernel) )) scalar057_06)

theorem coefficient_0769_0980 :
    rowColumnCheck integerGrams directData pair0769 980 = true :=
  row_decoded_column integerGrams directData pair0769 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair0980 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769
    pair0980 12 43 16 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0769.permutations pair_query0980.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0769 pair0980 769 980 1 1 6 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0769 pair_query0980 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 44 43 66 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0820 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 44 16 43 67 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0848 ordered_query1115 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 16 44 12 67 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2897 ordered_query2960 mixed_map067
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 44 16 12 66 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2925 ordered_query1084 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0769_1310 :
    rowColumnCheck integerGrams directData pair0769 1310 = true :=
  row_decoded_column integerGrams directData pair0769 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair1310 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769
    pair1310 12 43 23 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0769.permutations pair_query1310.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0769 pair1310 769 1310 1 1 6 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0769 pair_query1310 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23 45 43 98 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0827 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 45 23 43 99 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0849 ordered_query1584 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 23 45 12 99 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2904 ordered_query3027 mixed_map099
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45 23 12 98 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2926 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0769_1591 :
    rowColumnCheck integerGrams directData pair0769 1591 = true :=
  row_decoded_column integerGrams directData pair0769 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair1591 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769
    pair1591 12 43 30 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0769.permutations pair_query1591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0769 pair1591 769 1591 1 1 6 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0769 pair_query1591 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 30 46 43 96 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0834 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 46
    30 43 97 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0850 ordered_query2053 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 30 46 12 97 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2911 ordered_query3094 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 46
    30 12 96 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2927 ordered_query2022 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0769_2078 :
    rowColumnCheck integerGrams directData pair0769 2078 = true :=
  row_decoded_column integerGrams directData pair0769 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2078 12 43 47 57 0 0 0 0 0 pair_query0769.permutations pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2078 769 2078 1 1 6 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47
    57 43 81 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0851 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 57 47 43 80 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0861 ordered_query3192 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 47 57 12 80 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2928 ordered_query3831
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 57 47 12 81 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2938 ordered_query3161 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2098 :
    rowColumnCheck integerGrams directData pair0769 2098 = true :=
  row_decoded_column integerGrams directData pair0769 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2098 12 43 48 58 0 0 0 0 0 pair_query0769.permutations pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2098 769 2098 1 1 6 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 48
    58 43 89 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0852 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 58 48 43 88 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0862 ordered_query3259 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 48 58 12 88 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2929 ordered_query3898 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 58 48 12 89 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2939 ordered_query3228 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2117 :
    rowColumnCheck integerGrams directData pair0769 2117 = true :=
  row_decoded_column integerGrams directData pair0769 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2117 12 43 49 59 0 0 0 0 0 pair_query0769.permutations pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2117 769 2117 1 1 6 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 49
    59 43 217 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 59 49 43 216 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query3326 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 49 59 12 216 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2930 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 59 49 12 217 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2940 ordered_query3295
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2135 :
    rowColumnCheck integerGrams directData pair0769 2135 = true :=
  row_decoded_column integerGrams directData pair0769 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2135 12 43 50 60 0 0 0 0 0 pair_query0769.permutations pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2135 769 2135 1 1 6 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 50
    60 43 209 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0854 ordered_query4063 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 60 50 43 208 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0864 ordered_query3393 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 50 60 12 208 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2931 ordered_query4032 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 60 50 12 209 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2941 ordered_query3362
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2152 :
    rowColumnCheck integerGrams directData pair0769 2152 = true :=
  row_decoded_column integerGrams directData pair0769 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2152 12 43 51 61 0 0 0 0 0 pair_query0769.permutations pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2152 769 2152 1 1 6 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 51
    61 43 85 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 61 51 43 84 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query3460 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 61 12 84 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2932 ordered_query4099
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 51 12 85 2 23 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2942 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2168 :
    rowColumnCheck integerGrams directData pair0769 2168 = true :=
  row_decoded_column integerGrams directData pair0769 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2168 12 43 52 62 0 0 0 0 0 pair_query0769.permutations pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2168 769 2168 1 1 6 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 52
    62 43 21 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 62 52 43 20 2 9 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0866 ordered_query3527 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 52 62 12 20 2 27 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2933 ordered_query4166
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 62 52 12 21 2 23 18 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2943 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2183 :
    rowColumnCheck integerGrams directData pair0769 2183 = true :=
  row_decoded_column integerGrams directData pair0769 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2183 12 43 53 63 0 0 0 0 0 pair_query0769.permutations pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2183 769 2183 1 1 6 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    63 43 17 1 6 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0276 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 53 43 16 1 6 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 63 12 16 1 36 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2934 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 63 53 12 17 1 26 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2944 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1056 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2197 :
    rowColumnCheck integerGrams directData pair0769 2197 = true :=
  row_decoded_column integerGrams directData pair0769 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2197 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2197 12 43 54 64 0 0 0 0 0 pair_query0769.permutations pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2197 769 2197 1 1 6 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 54
    64 43 83 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0858 ordered_query4331 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 64 54 43 82 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0868 ordered_query3661 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 54 64 12 82 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2935 ordered_query4300
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 64 54 12 83 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2945 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2210 :
    rowColumnCheck integerGrams directData pair0769 2210 = true :=
  row_decoded_column integerGrams directData pair0769 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2210 12 43 55 65 0 0 0 0 0 pair_query0769.permutations pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2210 769 2210 1 1 6 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 55
    65 43 115 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0859 ordered_query4398 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 65 55 43 114 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0869 ordered_query3728 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 55 65 12 114 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2936 ordered_query4367
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 65 55 12 115 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2946 ordered_query3697 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0769_2222 :
    rowColumnCheck integerGrams directData pair0769 2222 = true :=
  row_decoded_column integerGrams directData pair0769 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0769 pair2222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0769 pair2222 12 43 56 66 0 0 0 0 0 pair_query0769.permutations pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0769 pair2222 769 2222 1 1 6 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0769 pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 56
    66 43 113 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0860 ordered_query4465 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 66 56 43 112 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0870 ordered_query3795 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 56 66 12 112 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2937 ordered_query4434
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 66 56 12 113 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2947 ordered_query3764 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0770_0770 :
    rowColumnCheck integerGrams directData pair0770 770 = true :=
  row_decoded_column integerGrams directData pair0770 pair0770 770 pair_query0770.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair0770 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0770 pair0770 12 44 12 44 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0770.permutations
    pair_query0770.permutations (row_hnum_of_cached_queries integerGrams directData pair0770 pair0770 770 770 67 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0770
    pair_query0770 holo_map067 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 44 44 0 0 12 44 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0848 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 44 12 44 67 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0848 ordered_query0848 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 12 44 12 67 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2960 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    44 12 12 0 0 44 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2992 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2960 (by decide +kernel) )) scalar030_06)

theorem coefficient_0770_0979 :
    rowColumnCheck integerGrams directData pair0770 979 = true :=
  row_decoded_column integerGrams directData pair0770 pair0979 979 pair_query0979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair0979 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0770
    pair0979 12 44 16 43 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0770.permutations pair_query0979.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0770 pair0979 770 979 67 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0770 pair_query0979 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 16 43 44 66 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0820 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 43 16 44 1 1 6 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0847 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 16 43 12 1 1 17 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2964
    ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 43 16 12 66 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2991 ordered_query1084 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0770_1172 :
    rowColumnCheck integerGrams directData pair0770 1172 = true :=
  row_decoded_column integerGrams directData pair0770 pair1172 1172 pair_query1172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair1172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0770 pair1172 12 44 20 42 0 0 0 0 0 pair_query0770.permutations pair_query1172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0770 pair1172 770 1172 67 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0770 pair_query1172 holo_map067 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    20 42 44 70 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 42 20 44 5 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query1384 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 20 42 12 5 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2968 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 20 12 70 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2990 ordered_query1352
    mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0770_1217 :
    rowColumnCheck integerGrams directData pair0770 1217 = true :=
  row_decoded_column integerGrams directData pair0770 pair1217 1217 pair_query1217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair1217 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0770 pair1217 12 44 21 41 0 0 0 0 0 pair_query0770.permutations pair_query1217.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0770 pair1217 770 1217 67 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0770 pair_query1217 holo_map067 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    21 41 44 6 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0825 ordered_query2791 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 41 21 44 69 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 41 12 69 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2969 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 41 21 12 6 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2989 ordered_query1419 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0770_1258 :
    rowColumnCheck integerGrams directData pair0770 1258 = true :=
  row_decoded_column integerGrams directData pair0770 pair1258 1258 pair_query1258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair1258 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0770
    pair1258 12 44 22 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0770.permutations pair_query1258.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0770 pair1258 770 1258 67 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0770 pair_query1258 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 22 37 44 2 1 6 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0826 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37
    22 44 65 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0841 ordered_query1518 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 22 37 12 65 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2970
    ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 22 12 2 1 17 16 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2985 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0696 (by decide +kernel) )) scalar030_03)

theorem coefficient_0770_1554 :
    rowColumnCheck integerGrams directData pair0770 1554 = true :=
  row_decoded_column integerGrams directData pair0770 pair1554 1554 pair_query1554.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair1554 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0770 pair1554 12 44 29 46 0 0 0 0 0 pair_query0770.permutations pair_query1554.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0770 pair1554 770 1554 67 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0770 pair_query1554 holo_map067 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29
    46 44 34 1 6 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0833 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 46 29 44 97 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0850 ordered_query1987 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 29 46 12 97 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2977 ordered_query3094
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 29 12 34 1 27 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2994 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1096 (by decide +kernel) )) scalar065_10)

theorem coefficient_0770_1791 :
    rowColumnCheck integerGrams directData pair0770 1791 = true :=
  row_decoded_column integerGrams directData pair0770 pair1791 1791 pair_query1791.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair1791 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0770 pair1791 12 44 36 45 0 0 0 0 0 pair_query0770.permutations pair_query1791.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0770 pair1791 770 1791 67 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0770 pair_query1791 holo_map067 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 36
    45 44 32 1 6 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0840 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 45 36 44 99 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0849 ordered_query2456 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 36 45 12 99 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2984 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 36 12 32 1 37 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1496 (by decide +kernel) )) scalar065_10)

theorem coefficient_0770_2184 :
    rowColumnCheck integerGrams directData pair0770 2184 = true :=
  row_decoded_column integerGrams directData pair0770 pair2184 2184 pair_query2184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair2184 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0770 pair2184 12 44 53 64 0 0 0 0 0 pair_query0770.permutations pair_query2184.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0770 pair2184 770 2184 67 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0770 pair_query2184 holo_map067 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    64 44 17 1 6 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 64 53 44 82 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0868 ordered_query3595 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 53 64 12 82 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3001 ordered_query4300
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 64 53 12 17 1 27 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3012 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1096 (by decide +kernel) )) scalar065_10)

theorem coefficient_0770_2196 :
    rowColumnCheck integerGrams directData pair0770 2196 = true :=
  row_decoded_column integerGrams directData pair0770 pair2196 2196 pair_query2196.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0770 pair2196 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0770 pair2196 12 44 54 63 0 0 0 0 0 pair_query0770.permutations pair_query2196.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0770 pair2196 770 2196 67 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0770 pair_query2196 holo_map067 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 54
    63 44 83 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0858 ordered_query4265 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 54 44 16 1 6 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 63 12 16 1 37 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3002 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 63 54 12 83 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3011 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0771_0771 :
    rowColumnCheck integerGrams directData pair0771 771 = true :=
  row_decoded_column integerGrams directData pair0771 pair0771 771 pair_query0771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair0771 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0771 pair0771 12 45 12 45 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0771.permutations
    pair_query0771.permutations (row_hnum_of_cached_queries integerGrams directData pair0771 pair0771 771 771 99 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0771
    pair_query0771 holo_map099 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 45 45 0 0 12 45 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0849 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 45 12 45 99 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0849 ordered_query0849 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 12 45 12 99 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3027 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    45 12 12 0 0 45 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3060 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3027 (by decide +kernel) )) scalar030_06)

theorem coefficient_0771_1267 :
    rowColumnCheck integerGrams directData pair0771 1267 = true :=
  row_decoded_column integerGrams directData pair0771 pair1267 1267 pair_query1267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1267 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0771 pair1267 12 45 22 46 0 0 0 0 0 pair_query0771.permutations pair_query1267.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0771 pair1267 771 1267 99 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1267 holo_map099 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 46 45 2 1 6 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0826 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 46 22 45 97 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0850 ordered_query1519 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 22 46 12 97 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3037 ordered_query3094
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 22 12 2 1 27 16 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3061 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1096 (by decide +kernel) )) scalar065_10)

theorem coefficient_0771_1308 :
    rowColumnCheck integerGrams directData pair0771 1308 = true :=
  row_decoded_column integerGrams directData pair0771 pair1308 1308 pair_query1308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1308 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0771
    pair1308 12 45 23 43 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0771.permutations pair_query1308.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0771 pair1308 771 1308 99 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1308 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 23 43 45 98 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0827 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 43 23 45 1 1 6 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0847 ordered_query1586 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 23 43 12 1 1 18 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3038
    ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 23 12 98 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3058 ordered_query1553 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0771_1473 :
    rowColumnCheck integerGrams directData pair0771 1473 = true :=
  row_decoded_column integerGrams directData pair0771 pair1473 1473 pair_query1473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1473 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0771 pair1473 12 45 27 42 0 0 0 0 0 pair_query0771.permutations pair_query1473.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0771 pair1473 771 1473 99 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1473 holo_map099 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    27 42 45 102 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0831 ordered_query2859 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 42 27 45 5 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query1854 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 27 42 12 5 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3042 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 42 27 12 102 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3057 ordered_query1821
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0771_1511 :
    rowColumnCheck integerGrams directData pair0771 1511 = true :=
  row_decoded_column integerGrams directData pair0771 pair1511 1511 pair_query1511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1511 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0771 pair1511 12 45 28 41 0 0 0 0 0 pair_query0771.permutations pair_query1511.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0771 pair1511 771 1511 99 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1511 holo_map099 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    28 41 45 38 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0832 ordered_query2792 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 41 28 45 69 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 41 12 69 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3043 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 41 28 12 38 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3056 ordered_query1888 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0771_1545 :
    rowColumnCheck integerGrams directData pair0771 1545 = true :=
  row_decoded_column integerGrams directData pair0771 pair1545 1545 pair_query1545.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1545 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0771
    pair1545 12 45 29 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0771.permutations pair_query1545.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0771 pair1545 771 1545 99 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1545 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29 37 45 34 1 6 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0833 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37
    29 45 65 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0841 ordered_query1988 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 29 37 12 65 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3044
    ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 29 12 34 1 17 16 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3052 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0696 (by decide +kernel) )) scalar030_03)

theorem coefficient_0771_1790 :
    rowColumnCheck integerGrams directData pair0771 1790 = true :=
  row_decoded_column integerGrams directData pair0771 pair1790 1790 pair_query1790.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair1790 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0771 pair1790 12 45 36 44 0 0 0 0 0 pair_query0771.permutations pair_query1790.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0771 pair1790 771 1790 99 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0771 pair_query1790 holo_map099 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    36 44 45 32 1 6 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0840 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 44 36 45 67 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0848 ordered_query2457 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 36 44 12 67 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3051 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 36 12 32 1 27 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3059 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1096 (by decide +kernel) )) scalar065_10)

theorem coefficient_0771_2185 :
    rowColumnCheck integerGrams directData pair0771 2185 = true :=
  row_decoded_column integerGrams directData pair0771 pair2185 2185 pair_query2185.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair2185 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0771 pair2185 12 45 53 65 0 0 0 0 0 pair_query0771.permutations pair_query2185.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0771 pair2185 771 2185 99 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0771 pair_query2185 holo_map099 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    65 45 17 1 6 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query4400 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 65 53 45 114 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0869 ordered_query3596 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 53 65 12 114 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3068 ordered_query4367
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 65 53 12 17 1 28 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3080 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0771_2208 :
    rowColumnCheck integerGrams directData pair0771 2208 = true :=
  row_decoded_column integerGrams directData pair0771 pair2208 2208 pair_query2208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0771 pair2208 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0771 pair2208 12 45 55 63 0 0 0 0 0 pair_query0771.permutations pair_query2208.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0771 pair2208 771 2208 99 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0771 pair_query2208 holo_map099 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 55
    63 45 115 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0859 ordered_query4266 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 55 45 16 1 6 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 55 63 12 16 1 38 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3070 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 63 55 12 115 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3078 ordered_query3697 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0772_0772 :
    rowColumnCheck integerGrams directData pair0772 772 = true :=
  row_decoded_column integerGrams directData pair0772 pair0772 772 pair_query0772.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair0772 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0772 pair0772 12 46 12 46 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0772.permutations
    pair_query0772.permutations (row_hnum_of_cached_queries integerGrams directData pair0772 pair0772 772 772 97 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0772
    pair_query0772 holo_map097 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 46 46 0 0 12 46 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0816 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0850 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 46 12 46 97 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0850 ordered_query0850 First066Data.first066_mixed_map097
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 12 46 12 97 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3094 ordered_query3094 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 46 12 12 0 0 46 12 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3128 ordered_query0816
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3094 (by decide +kernel) )) scalar030_06)

theorem coefficient_0772_1266 :
    rowColumnCheck integerGrams directData pair0772 1266 = true :=
  row_decoded_column integerGrams directData pair0772 pair1266 1266 pair_query1266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0772 pair1266 12 46 22 45 0 0 0 0 0 pair_query0772.permutations pair_query1266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0772 pair1266 772 1266 97 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1266 holo_map097 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    22 45 46 2 1 6 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0826 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 45 22 46 99 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0849 ordered_query1520 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 22 45 12 99 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3104 ordered_query3027 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 22 12 2 1 37 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3127 ordered_query1486
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1496 (by decide +kernel) )) scalar065_10)

theorem coefficient_0772_1552 :
    rowColumnCheck integerGrams directData pair0772 1552 = true :=
  row_decoded_column integerGrams directData pair0772 pair1552 1552 pair_query1552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1552 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0772 pair1552 12 46 29 44 0 0 0 0 0 pair_query0772.permutations pair_query1552.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0772 pair1552 772 1552 97 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1552 holo_map097 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    29 44 46 34 1 6 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0833 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 44 29 46 67 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0848 ordered_query1989 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 29 44 12 67 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3111 ordered_query2960 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 29 12 34 1 37 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3126 ordered_query1955
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1496 (by decide +kernel) )) scalar065_10)

theorem coefficient_0772_1588 :
    rowColumnCheck integerGrams directData pair0772 1588 = true :=
  row_decoded_column integerGrams directData pair0772 pair1588 1588 pair_query1588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1588 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0772
    pair1588 12 46 30 43 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0772.permutations pair_query1588.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0772 pair1588 772 1588 97 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1588 holo_map097
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 30 43 46 96 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0834 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 43
    30 46 1 1 6 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0847 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 30 43 12 1 1 19 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3112 ordered_query2893 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0776 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 43 30 12 96 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3125 ordered_query2022 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) )) scalar030_04)

theorem coefficient_0772_1725 :
    rowColumnCheck integerGrams directData pair0772 1725 = true :=
  row_decoded_column integerGrams directData pair0772 pair1725 1725 pair_query1725.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1725 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0772 pair1725 12 46 34 42 0 0 0 0 0 pair_query0772.permutations pair_query1725.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0772 pair1725 772 1725 97 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1725 holo_map097 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    34 42 46 100 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0838 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 42 34 46 5 2 9 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0846 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 42 12 5 2 16 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3116 ordered_query2826 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 42 34 12 100 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3124 ordered_query2290
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0772_1756 :
    rowColumnCheck integerGrams directData pair0772 1756 = true :=
  row_decoded_column integerGrams directData pair0772 pair1756 1756 pair_query1756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1756 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0772 pair1756 12 46 35 41 0 0 0 0 0 pair_query0772.permutations pair_query1756.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0772 pair1756 772 1756 97 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1756 holo_map097 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    35 41 46 36 2 9 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0839 ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 41 35 46 69 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 41 12 69 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3117 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 41 35 12 36 2 14 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3123 ordered_query2357
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0772_1783 :
    rowColumnCheck integerGrams directData pair0772 1783 = true :=
  row_decoded_column integerGrams directData pair0772 pair1783 1783 pair_query1783.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair1783 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0772
    pair1783 12 46 36 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0772.permutations pair_query1783.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0772 pair1783 772 1783 97 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0772 pair_query1783 holo_map097
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 36 37 46 32 1 6 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0840 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 37
    36 46 65 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0841 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 36 37 12 65 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3118
    ordered_query2491 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 36 12 32 1 17 16 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3119 ordered_query2424 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0696 (by decide +kernel) )) scalar030_03)

theorem coefficient_0772_2186 :
    rowColumnCheck integerGrams directData pair0772 2186 = true :=
  row_decoded_column integerGrams directData pair0772 pair2186 2186 pair_query2186.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair2186 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0772 pair2186 12 46 53 66 0 0 0 0 0 pair_query0772.permutations pair_query2186.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0772 pair2186 772 2186 97 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0772 pair_query2186 holo_map097 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 53
    66 46 17 1 6 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0857 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 66 53 46 112 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0870 ordered_query3597 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 53 66 12 112 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3135 ordered_query4434
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66 53 12 17 1 29 16 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3148 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1176 (by decide +kernel) )) scalar065_10)

theorem coefficient_0772_2219 :
    rowColumnCheck integerGrams directData pair0772 2219 = true :=
  row_decoded_column integerGrams directData pair0772 pair2219 2219 pair_query2219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0772 pair2219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0772 pair2219 12 46 56 63 0 0 0 0 0 pair_query0772.permutations pair_query2219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0772 pair2219 772 2219 97 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0772 pair_query2219 holo_map097 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 56
    63 46 113 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0860 ordered_query4267 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 63 56 46 16 1 6 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0867 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 63 12 16 1 39 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query4233
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1576 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 63 56 12 113 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3145 ordered_query3764 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0773_0053 :
    rowColumnCheck integerGrams directData pair0773 53 = true :=
  row_decoded_column integerGrams directData pair0773 pair0053 53 pair_query0053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair0053 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0773 pair0053 12 47 0 53 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0773.permutations
    pair_query0053.permutations (row_hnum_of_cached_queries integerGrams directData pair0773 pair0053 773 53 81 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0773
    pair_query0053 holo_map081 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 0 53 47 64 1 10 18 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0804 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    53 0 47 17 1 6 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0857 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 53 12 17 1 10 16 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query3563 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0416 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 53 0 12 64 1 8 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3202 ordered_query0012 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0320 (by decide +kernel) )) scalar030_05)

theorem coefficient_0773_0310 :
    rowColumnCheck integerGrams directData pair0773 310 = true :=
  row_decoded_column integerGrams directData pair0773 pair0310 310 pair_query0310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair0310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0773 pair0310 12 47 4 52 0 0 0 0 0 pair_query0773.permutations pair_query0310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0773 pair0310 773 310 81 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0773 pair_query0310 holo_map081 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4
    52 47 68 1 30 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1218 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 12 52 4 47 21 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0856 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 52 12 21 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3153 ordered_query3496 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 4 12 68 1 8 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0280 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0340 (by decide +kernel) )) scalar065_10)

theorem coefficient_0773_0551 :
    rowColumnCheck integerGrams directData pair0773 551 = true :=
  row_decoded_column integerGrams directData pair0773 pair0551 551 pair_query0551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair0551 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0773 pair0551 12 47 8 51 0 0 0 0 0 pair_query0773.permutations pair_query0551.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0773 pair0551 773 551 81 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0773 pair_query0551 holo_map081 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8
    51 47 4 1 30 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0812 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 51 8 47 85 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 51 12 85 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3157 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 8 12 4 1 8 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0548 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0340 (by decide +kernel) )) scalar065_10)

theorem coefficient_0773_0773 :
    rowColumnCheck integerGrams directData pair0773 773 = true :=
  row_decoded_column integerGrams directData pair0773 pair0773 773 pair_query0773.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair0773 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0773
    pair0773 12 47 12 47 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0773.permutations pair_query0773.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0773 pair0773 773 773 81 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0773 pair_query0773 holo_map081 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 12 47 47 0 0 12 47 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0816
    ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0851 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 47 12 47 81 2 1 1 28
    1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0851 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 47 12 81 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3161 ordered_query3161
    mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 12 12 0 0 47 12 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3196 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3161 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0773_0828 :
    rowColumnCheck integerGrams directData pair0773 828 = true :=
  row_decoded_column integerGrams directData pair0773 pair0828 828 pair_query0828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair0828 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0773 pair0828 12 47 13 48 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0773.permutations
    pair_query0828.permutations (row_hnum_of_cached_queries integerGrams directData pair0773 pair0828 773 828 81 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0773
    pair_query0828 holo_map081 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 48 47 8 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0817 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    48 13 47 89 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0852 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13 48 12 89 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3162
    ordered_query3228 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 13 12 8 1 8 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0333
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0773_0882 :
    rowColumnCheck integerGrams directData pair0773 882 = true :=
  row_decoded_column integerGrams directData pair0773 pair0882 882 pair_query0882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair0882 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0773 pair0882 12 47 14 49 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0773.permutations
    pair_query0882.permutations (row_hnum_of_cached_queries integerGrams directData pair0773 pair0882 773 882 81 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0773
    pair_query0882 holo_map081 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 49 47 136 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0818 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    49 14 47 217 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0853 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14 49 12 217 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3163
    ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 14 12 136 1 8 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0333
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0773_0935 :
    rowColumnCheck integerGrams directData pair0773 935 = true :=
  row_decoded_column integerGrams directData pair0773 pair0935 935 pair_query0935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair0935 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0773 pair0935 12 47 15 50 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0773.permutations
    pair_query0935.permutations (row_hnum_of_cached_queries integerGrams directData pair0773 pair0935 773 935 81 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0773
    pair_query0935 holo_map081 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 50 47 128 1 3 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0819 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    50 15 47 209 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0854 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 50 12 209 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3164
    ordered_query3362 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 15 12 128 1 8 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3199 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0333
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0773_1275 :
    rowColumnCheck integerGrams directData pair0773 1275 = true :=
  row_decoded_column integerGrams directData pair0773 pair1275 1275 pair_query1275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair1275 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0773 pair1275 12 47 22 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0773.permutations
    pair_query1275.permutations (row_hnum_of_cached_queries integerGrams directData pair0773 pair1275 773 1275 81 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0773
    pair_query1275 holo_map081 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 22 54 47 2 1 6 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0826 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 54 22 47 83 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0858 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 22 54 12 83 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3171 ordered_query3630 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    54 22 12 2 1 8 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3203 ordered_query1486 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0336 (by decide +kernel) )) scalar063_03)

theorem coefficient_0773_1563 :
    rowColumnCheck integerGrams directData pair0773 1563 = true :=
  row_decoded_column integerGrams directData pair0773 pair1563 1563 pair_query1563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair1563 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0773 pair1563 12 47 29 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0773.permutations
    pair_query1563.permutations (row_hnum_of_cached_queries integerGrams directData pair0773 pair1563 773 1563 81 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0773
    pair_query1563 holo_map081 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 29 55 47 34 1 6 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0833 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 55 29 47 115 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0859 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 29 55 12 115 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3178 ordered_query3697 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    55 29 12 34 1 8 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3204 ordered_query1955 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0336 (by decide +kernel) )) scalar063_03)

theorem coefficient_0773_1802 :
    rowColumnCheck integerGrams directData pair0773 1802 = true :=
  row_decoded_column integerGrams directData pair0773 pair1802 1802 pair_query1802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0773 pair1802 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0773 pair1802 12 47 36 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0773.permutations
    pair_query1802.permutations (row_hnum_of_cached_queries integerGrams directData pair0773 pair1802 773 1802 81 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0773
    pair_query1802 holo_map081 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 36 56 47 32 1 6 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0840 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 12 56 36 47 113 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0860 ordered_query2459 First066Data.first066_mixed_map113
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 36 56 12 113 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3185 ordered_query3764 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 56 36 12 32 1 8 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3205 ordered_query2424
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0336 (by decide +kernel) )) scalar063_03)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
