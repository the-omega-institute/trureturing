/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/ColumnBatches/Batch002.coefficient_2182_0295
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

theorem coefficient_2182_0295 :
    rowColumnCheck integerGrams directData pair2182 295 = true :=
  row_decoded_column integerGrams directData pair2182 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0295 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182
    pair0295 53 62 4 37 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query2182.permutations pair_query0295.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2182 pair0295 2182 295 5 2 13 1 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0295 holo_map005
    holo_dim2 holo_nums2 entry_holo2_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 37 62 85 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query3555 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 4 62 80 2 21 9 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3588 ordered_query0330 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0597 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 37 53 80 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4158
    ordered_query2532 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 4 53 85 2 25 8 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query4191 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0708
    (by decide +kernel) )) scalar056_00)

theorem coefficient_2182_0358 :
    rowColumnCheck integerGrams directData pair2182 358 = true :=
  row_decoded_column integerGrams directData pair2182 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0358 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182
    pair0358 53 62 5 38 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2182.permutations pair_query0358.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2182 pair0358 2182 358 5 2 13 2 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0358 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 38 62 93 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3556 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 38 5 62 88 3 15 6 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3589 ordered_query0397 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 5 38 53 88 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4159 ordered_query2599
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 5 53 93 3 17 5 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4192 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_2182_0420 :
    rowColumnCheck integerGrams directData pair2182 420 = true :=
  row_decoded_column integerGrams directData pair2182 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0420 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182
    pair0420 53 62 6 39 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2182.permutations pair_query0420.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2182 pair0420 2182 420 5 2 13 3 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0420 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 39 62 221 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3557 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 39 6 62 216 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3590 ordered_query0464 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 6 39 53 216 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4160 ordered_query2666
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 39 6 53 221 3 17 5 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4193 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_2182_0481 :
    rowColumnCheck integerGrams directData pair2182 481 = true :=
  row_decoded_column integerGrams directData pair2182 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0481 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182
    pair0481 53 62 7 40 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2182.permutations pair_query0481.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2182 pair0481 2182 481 5 2 13 4 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0481 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 40 62 213 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3558 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 40 7 62 208 3 15 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3591 ordered_query0531 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0276
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 7 40 53 208 3 12 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4161 ordered_query2733
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 40 7 53 213 3 17 5 18 (-1) (-1) 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4194 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311 (by decide +kernel) )) scalar063_01)

theorem coefficient_2182_0543 :
    rowColumnCheck integerGrams directData pair2182 543 = true :=
  row_decoded_column integerGrams directData pair2182 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0543 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182 pair0543 53 62 8 43 0 0 0 0 0 pair_query2182.permutations pair_query0543.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2182 pair0543 2182 543 5 2 13 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0543 holo_map005 holo_dim2 holo_nums2 entry_holo2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8
    43 62 21 2 19 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 8 62 16 1 26 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 43 53 16 1 15 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4162 ordered_query2934
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 43 8 53 21 2 26 8 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4197 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) )) scalar065_10)

theorem coefficient_2182_0768 :
    rowColumnCheck integerGrams directData pair2182 768 = true :=
  row_decoded_column integerGrams directData pair2182 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair0768 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182 pair0768 53 62 12 42 0 0 0 0 0 pair_query2182.permutations pair_query0768.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2182 pair0768 2182 768 5 2 13 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query0768 holo_map005 holo_dim2 holo_nums2 entry_holo2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12
    42 62 17 1 16 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3563 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0665 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 42 12 62 20 2 23 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3593 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 42 53 20 2 18 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4166 ordered_query2867
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 12 53 17 1 35 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4196 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1406 (by decide +kernel) )) scalar065_10)

theorem coefficient_2182_1174 :
    rowColumnCheck integerGrams directData pair2182 1174 = true :=
  row_decoded_column integerGrams directData pair2182 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair1174 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182
    pair1174 53 62 20 44 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2182.permutations pair_query1174.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2182 pair1174 2182 1174 5 2 13 5 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query1174 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 44 62 87 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3571 ordered_query3010 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 44 20 62 82 3 14 4 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3595 ordered_query1402 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 20 44 53 82 3 9 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4174
    ordered_query3001 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 44 20 53 87 3 16 3 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4198 ordered_query1393 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2182_1476 :
    rowColumnCheck integerGrams directData pair2182 1476 = true :=
  row_decoded_column integerGrams directData pair2182 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair1476 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182
    pair1476 53 62 27 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2182.permutations pair_query1476.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2182 pair1476 2182 1476 5 2 13 6 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query1476 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 27 45 62 119 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3578 ordered_query3077 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 45 27 62 114 3 14 4 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3596 ordered_query1871 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 27 45 53 114 3 9 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4181
    ordered_query3068 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 45 27 53 119 3 16 3
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4199 ordered_query1862 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2182_1729 :
    rowColumnCheck integerGrams directData pair2182 1729 = true :=
  row_decoded_column integerGrams directData pair2182 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair1729 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182
    pair1729 53 62 34 46 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2182.permutations pair_query1729.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2182 pair1729 2182 1729 5 2 13 7 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query1729 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 34 46 62 117 3 10 15 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3585 ordered_query3144 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 46
    34 62 112 3 14 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3597 ordered_query2340 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 34 46 53 112 3 9 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query4188 ordered_query3135 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 46 34 53 117 3 16 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4200 ordered_query2331 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0291 (by decide +kernel) )) scalar063_01)

theorem coefficient_2182_2082 :
    rowColumnCheck integerGrams directData pair2182 2082 = true :=
  row_decoded_column integerGrams directData pair2182 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair2082 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182 pair2082 53 62 47 61 0 0 0 0 0 pair_query2182.permutations pair_query2082.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2182 pair2082 2182 2082 5 2 13 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query2082 holo_map005 holo_dim2 holo_nums2 entry_holo2_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    47 61 62 64 1 18 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0759 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 61 47 62 69 2 23 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3612 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0664 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 61 53 69 2 25 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4201 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 47 53 64 1 29 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4215 ordered_query3202 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1168 (by decide +kernel) )) scalar065_10)

theorem coefficient_2182_2148 :
    rowColumnCheck integerGrams directData pair2182 2148 = true :=
  row_decoded_column integerGrams directData pair2182 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair2148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182 pair2148 53 62 51 57 0 0 0 0 0 pair_query2182.permutations pair_query2148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2182 pair2148 2182 2148 5 2 13 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query2148 holo_map005 holo_dim2 holo_nums2 entry_holo2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    51 57 62 68 1 38 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1529 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 57 51 62 65 2 21 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3608 ordered_query3479 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 51 57 53 65 2 26 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4205 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 51 53 68 1 19 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4211 ordered_query3470
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0788 (by decide +kernel) )) scalar065_10)

theorem coefficient_2182_2169 :
    rowColumnCheck integerGrams directData pair2182 2169 = true :=
  row_decoded_column integerGrams directData pair2182 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair2169 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2182 pair2169 53 62 52 63 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query2182.permutations
    pair_query2169.permutations (row_hnum_of_cached_queries integerGrams directData pair2182 pair2169 2182 2169 5 2 13 12 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query2182
    pair_query2169 holo_map005 holo_dim2 holo_nums2 entry_holo2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 63 62 4 1 38 39 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query3603 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    63 52 62 1 1 26 25 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3614 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 63 53 1 1 35 36 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query4206 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1436 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 63 52 53 4 1 29 28 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query4217 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1188 (by decide +kernel) )) scalar056_11)

theorem coefficient_2182_2182 :
    rowColumnCheck integerGrams directData pair2182 2182 = true :=
  row_decoded_column integerGrams directData pair2182 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2182 pair2182 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2182
    pair2182 53 62 53 62 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query2182.permutations pair_query2182.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2182 pair2182 2182 2182 5 2 13 13 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query2182 pair_query2182 holo_map005
    holo_dim2 holo_nums2 entry_holo2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 62 62 0 0 53 62 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query3604 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62
    53 62 5 2 23 23 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query3613 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0667 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 62 53 5 2 26 26 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query4207
    ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0754 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 62 53 53 0 0 62 53 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query4216 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4207 (by decide +kernel) )) scalar056_15)

theorem coefficient_2183_0037 :
    rowColumnCheck integerGrams directData pair2183 37 = true :=
  row_decoded_column integerGrams directData pair2183 pair0037 37 pair_query0037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair0037 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair0037 53 63 0 37 0 0 0 0 0 pair_query2183.permutations pair_query0037.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair0037 2183 37 1 1 16 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query0037 holo_map001 holo_dim1 holo_nums1 entry_holo1_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 37
    63 81 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3551 ordered_query2542 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 37 0 63 80 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query0063 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0588 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 0 37 53 80 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4221 ordered_query2532
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 37 0 53 81 2 25 0 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4258 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_0104 :
    rowColumnCheck integerGrams directData pair2183 104 = true :=
  row_decoded_column integerGrams directData pair2183 pair0104 104 pair_query0104.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair0104 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair0104 53 63 1 38 0 0 0 0 0 pair_query2183.permutations pair_query0104.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair0104 2183 104 1 1 16 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query0104 holo_map001 holo_dim1 holo_nums1 entry_holo1_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1
    38 63 89 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3552 ordered_query2609 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 38 1 63 88 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3589 ordered_query0130 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 1 38 53 88 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4222 ordered_query2599 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 38 1 53 89 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4259 ordered_query0120 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_0170 :
    rowColumnCheck integerGrams directData pair2183 170 = true :=
  row_decoded_column integerGrams directData pair2183 pair0170 170 pair_query0170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair0170 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair0170 53 63 2 39 0 0 0 0 0 pair_query2183.permutations pair_query0170.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair0170 2183 170 1 1 16 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query0170 holo_map001 holo_dim1 holo_nums1 entry_holo1_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2
    39 63 217 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query2676 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 39 2 63 216 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3590 ordered_query0197 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 2 39 53 216 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4223 ordered_query2666 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 39 2 53 217 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4260 ordered_query0187 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_0235 :
    rowColumnCheck integerGrams directData pair2183 235 = true :=
  row_decoded_column integerGrams directData pair2183 pair0235 235 pair_query0235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair0235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair0235 53 63 3 40 0 0 0 0 0 pair_query2183.permutations pair_query0235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair0235 2183 235 1 1 16 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query0235 holo_map001 holo_dim1 holo_nums1 entry_holo1_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3
    40 63 209 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3554 ordered_query2743 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 40 3 63 208 3 15 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3591 ordered_query0264 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 3 40 53 208 3 11 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4224 ordered_query2733 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 40 3 53 209 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4261 ordered_query0254 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_0299 :
    rowColumnCheck integerGrams directData pair2183 299 = true :=
  row_decoded_column integerGrams directData pair2183 pair0299 299 pair_query0299.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair0299 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair0299 53 63 4 41 0 0 0 0 0 pair_query2183.permutations pair_query0299.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair0299 2183 299 1 1 16 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query0299 holo_map001 holo_dim1 holo_nums1 entry_holo1_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4
    41 63 85 2 19 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 41 4 63 84 2 23 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3592 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 41 53 84 2 19 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4225 ordered_query2800
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 4 53 85 2 27 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4262 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_0542 :
    rowColumnCheck integerGrams directData pair2183 542 = true :=
  row_decoded_column integerGrams directData pair2183 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair0542 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair0542 53 63 8 42 0 0 0 0 0 pair_query2183.permutations pair_query0542.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair0542 2183 542 1 1 16 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query0542 holo_map001 holo_dim1 holo_nums1 entry_holo1_0325 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8
    42 63 21 2 19 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 42 8 63 20 2 23 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3593 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 42 53 20 2 19 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4229 ordered_query2867
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 8 53 21 2 27 8 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4263 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0764 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_0769 :
    rowColumnCheck integerGrams directData pair2183 769 = true :=
  row_decoded_column integerGrams directData pair2183 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair0769 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair0769 53 63 12 43 0 0 0 0 0 pair_query2183.permutations pair_query0769.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair0769 2183 769 1 1 16 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query0769 holo_map001 holo_dim1 holo_nums1 entry_holo1_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12
    43 63 17 1 16 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3563 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0666 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 12 63 16 1 26 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 43 53 16 1 16 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4233 ordered_query2934
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0676 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 12 53 17 1 36 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4264 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1446 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_0980 :
    rowColumnCheck integerGrams directData pair2183 980 = true :=
  row_decoded_column integerGrams directData pair2183 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair0980 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair0980 53 63 16 44 0 0 0 0 0 pair_query2183.permutations pair_query0980.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair0980 2183 980 1 1 16 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query0980 holo_map001 holo_dim1 holo_nums1 entry_holo1_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 16
    44 63 83 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3567 ordered_query3011 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 44 16 63 82 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3595 ordered_query1135 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 16 44 53 82 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4237 ordered_query3001
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 44 16 53 83 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4265 ordered_query1125 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_1310 :
    rowColumnCheck integerGrams directData pair2183 1310 = true :=
  row_decoded_column integerGrams directData pair2183 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair1310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair1310 53 63 23 45 0 0 0 0 0 pair_query2183.permutations pair_query1310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair1310 2183 1310 1 1 16 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query1310 holo_map001 holo_dim1 holo_nums1 entry_holo1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 23
    45 63 115 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3574 ordered_query3078 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 45 23 63 114 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3596 ordered_query1604 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 23 45 53 114 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4244 ordered_query3068
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 45 23 53 115 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4266 ordered_query1594 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_1591 :
    rowColumnCheck integerGrams directData pair2183 1591 = true :=
  row_decoded_column integerGrams directData pair2183 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair1591 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183 pair1591 53 63 30 46 0 0 0 0 0 pair_query2183.permutations pair_query1591.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2183 pair1591 2183 1591 1 1 16 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query1591 holo_map001 holo_dim1 holo_nums1 entry_holo1_0329 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 30
    46 63 113 3 8 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3581 ordered_query3145 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0159 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 46 30 63 112 3 14 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3597 ordered_query2073 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 30 46 53 112 3 8 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4251 ordered_query3135
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 46 30 53 113 3 16 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4267 ordered_query2063 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0289 (by decide +kernel) )) scalar065_10)

theorem coefficient_2183_2078 :
    rowColumnCheck integerGrams directData pair2183 2078 = true :=
  row_decoded_column integerGrams directData pair2183 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2078 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2078 53 63 47 57 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2183.permutations
    pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2078 2183 2078 1 1 16 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0330 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 57 63 64 1 18 9 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3598 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    57 47 63 65 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3608 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 47 57 53 65 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query4268
    ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 47 53 64 1 19 8 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query4278 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0768
    (by decide +kernel) )) scalar065_11)

theorem coefficient_2183_2098 :
    rowColumnCheck integerGrams directData pair2183 2098 = true :=
  row_decoded_column integerGrams directData pair2183 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2098 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2098 53 63 48 58 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2183.permutations
    pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2098 2183 2098 1 1 16 11 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 58 63 72 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3599 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    58 48 63 73 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3609 ordered_query3279 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 48 58 53 73 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4269
    ordered_query3939 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 48 53 72 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4279 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2183_2117 :
    rowColumnCheck integerGrams directData pair2183 2117 = true :=
  row_decoded_column integerGrams directData pair2183 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2117 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2117 53 63 49 59 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2183.permutations
    pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2117 2183 2117 1 1 16 12 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 59 63 200 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3600 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    59 49 63 201 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3610 ordered_query3346 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 49 59 53 201 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4270
    ordered_query4006 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 49 53 200 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4280 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2183_2135 :
    rowColumnCheck integerGrams directData pair2183 2135 = true :=
  row_decoded_column integerGrams directData pair2183 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2135 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2135 53 63 50 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2183.permutations
    pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2135 2183 2135 1 1 16 13 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0333 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 60 63 192 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3601 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    60 50 63 193 3 15 14 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3611 ordered_query3413 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 50 60 53 193 3 17 16 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4271
    ordered_query4073 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 50 53 192 2 16 6 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4281 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2183_2152 :
    rowColumnCheck integerGrams directData pair2183 2152 = true :=
  row_decoded_column integerGrams directData pair2183 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2152 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2152 53 63 51 61 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2183.permutations
    pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2152 2183 2152 1 1 16 14 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 61 63 68 1 38 29 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3602 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1549 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    61 51 63 69 2 23 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3612 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 61 53 69 2 27 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query4272 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    61 51 53 68 1 39 28 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4282 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1588 (by decide +kernel) )) scalar065_13)

theorem coefficient_2183_2168 :
    rowColumnCheck integerGrams directData pair2183 2168 = true :=
  row_decoded_column integerGrams directData pair2183 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2168 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2168 53 63 52 62 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2183.permutations
    pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2168 2183 2168 1 1 16 15 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 62 63 4 1 38 29 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3603 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1549 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    62 52 63 5 2 23 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3613 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0666 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 52 62 53 5 2 27 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query4273
    ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0782 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 52 53 4 1 39 28 40 1 1
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query4283 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1588
    (by decide +kernel) )) scalar065_13)

theorem coefficient_2183_2183 :
    rowColumnCheck integerGrams directData pair2183 2183 = true :=
  row_decoded_column integerGrams directData pair2183 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2183 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2183
    pair2183 53 63 53 63 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2183.permutations pair_query2183.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2183 pair2183 2183 2183 1 1 16 16 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2183 pair_query2183 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 63 63 0 0 53 63 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3604 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3614 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63
    53 63 1 1 26 26 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3614 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 63 53 1 1 36 36 40 1 1 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query4274 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1476 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 63 63 53 53 0 0 63 53 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query4284 ordered_query3604 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4274 (by decide +kernel) )) scalar065_14)

theorem coefficient_2183_2197 :
    rowColumnCheck integerGrams directData pair2183 2197 = true :=
  row_decoded_column integerGrams directData pair2183 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2197 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2197 53 63 54 64 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2183.permutations
    pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2197 2183 2197 1 1 16 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0337 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 54 64 63 66 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3605 ordered_query4351 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    64 54 63 67 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3615 ordered_query3681 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 54 64 53 67 3 16 17 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4275
    ordered_query4341 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 64 54 53 66 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4285 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2183_2210 :
    rowColumnCheck integerGrams directData pair2183 2210 = true :=
  row_decoded_column integerGrams directData pair2183 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2210 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2210 53 63 55 65 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2183.permutations
    pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2210 2183 2210 1 1 16 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0338 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 65 63 98 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3606 ordered_query4418 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    65 55 63 99 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3616 ordered_query3748 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 55 65 53 99 3 16 17 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4276
    ordered_query4408 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 65 55 53 98 2 7 15 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4286 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2183_2222 :
    rowColumnCheck integerGrams directData pair2183 2222 = true :=
  row_decoded_column integerGrams directData pair2183 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2183 pair2222 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2183 pair2222 53 63 56 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2183.permutations
    pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData pair2183 pair2222 2183 2222 1 1 16 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2183
    pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0339 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 56 66 63 96 2 6 16 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3607 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0184 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 66 56 63 97 3 14 15 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3617 ordered_query3815 First066Data.first066_mixed_map097
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 56 66 53 97 3 16 17 18 1 1 (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query4277 ordered_query4475 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0305 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 66 56 53 96 2 7 15 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query4287 ordered_query3805
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0211 (by decide +kernel) )) scalar065_12)

theorem coefficient_2184_0770 :
    rowColumnCheck integerGrams directData pair2184 770 = true :=
  row_decoded_column integerGrams directData pair2184 pair0770 770 pair_query0770.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair0770 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2184 pair0770 53 64 12 44 0 0 0 0 0 pair_query2184.permutations pair_query0770.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2184 pair0770 2184 770 67 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2184 pair_query0770 holo_map067 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12
    44 64 17 1 16 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3563 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0667 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 44 12 64 82 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3595 ordered_query0868 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 12 44 53 82 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4300 ordered_query3001
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 12 53 17 1 37 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4332 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1486 (by decide +kernel) )) scalar065_10)

theorem coefficient_2184_0979 :
    rowColumnCheck integerGrams directData pair2184 979 = true :=
  row_decoded_column integerGrams directData pair2184 pair0979 979 pair_query0979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair0979 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2184 pair0979 53 64 16 43 0 0 0 0 0 pair_query2184.permutations pair_query0979.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2184 pair0979 2184 979 67 3 7 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2184 pair_query0979 holo_map067 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 16
    43 64 83 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3567 ordered_query2945 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 16 64 16 1 26 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 43 53 16 1 17 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4304 ordered_query2934
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0716 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 43 16 53 83 3 17 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4331 ordered_query1125 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_2184_1172 :
    rowColumnCheck integerGrams directData pair2184 1172 = true :=
  row_decoded_column integerGrams directData pair2184 pair1172 1172 pair_query1172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair1172 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2184 pair1172 53 64 20 42 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2184.permutations
    pair_query1172.permutations (row_hnum_of_cached_queries integerGrams directData pair2184 pair1172 2184 1172 67 3 7 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2184
    pair_query1172 holo_map067 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 42 64 87 3 10 14 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3571 ordered_query2878 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 42 20 64 20 2 23 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3593 ordered_query1404
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20 42 53 20 2 14 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4308 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 42 20 53 87 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4330
    ordered_query1393 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_01)

theorem coefficient_2184_1217 :
    rowColumnCheck integerGrams directData pair2184 1217 = true :=
  row_decoded_column integerGrams directData pair2184 pair1217 1217 pair_query1217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair1217 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2184
    pair1217 53 64 21 41 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2184.permutations pair_query1217.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2184 pair1217 2184 1217 67 3 7 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2184 pair_query1217 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 21 41 64 23 3 10 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3572 ordered_query2811 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 21 64 84 2 23 5 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3592 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0649 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 41 53 84 2 14 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4309
    ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 41 21 53 23 3 17 3 18
    (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4329 ordered_query1460 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2184_1258 :
    rowColumnCheck integerGrams directData pair2184 1258 = true :=
  row_decoded_column integerGrams directData pair2184 pair1258 1258 pair_query1258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair1258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2184 pair1258 53 64 22 37 0 0 0 0 0 pair_query2184.permutations pair_query1258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2184 pair1258 2184 1258 67 3 7 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2184 pair_query1258 holo_map067 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 22
    37 64 19 2 16 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3573 ordered_query2543 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 37 22 64 80 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query1538 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 22 37 53 80 2 14 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4310 ordered_query2532
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 22 53 19 2 25 7 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4325 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )) scalar065_10)

theorem coefficient_2184_1554 :
    rowColumnCheck integerGrams directData pair2184 1554 = true :=
  row_decoded_column integerGrams directData pair2184 pair1554 1554 pair_query1554.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair1554 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2184
    pair1554 53 64 29 46 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2184.permutations pair_query1554.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2184 pair1554 2184 1554 67 3 7 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2184 pair_query1554 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 29 46 64 51 2 16 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3580 ordered_query3146 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 46
    29 64 112 3 14 5 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3597 ordered_query2007 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 29 46 53 112 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4317 ordered_query3135 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 64 46 29 53 51 2 26 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4334 ordered_query1996 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) )) scalar056_06)

theorem coefficient_2184_1791 :
    rowColumnCheck integerGrams directData pair2184 1791 = true :=
  row_decoded_column integerGrams directData pair2184 pair1791 1791 pair_query1791.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair1791 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2184 pair1791 53 64 36 45 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2184.permutations
    pair_query1791.permutations (row_hnum_of_cached_queries integerGrams directData pair2184 pair1791 2184 1791 67 3 7 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2184
    pair_query1791 holo_map067 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 36 45 64 49 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3587 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 45 36 64 114 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3596 ordered_query2476 First066Data.first066_mixed_map114
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 36 45 53 114 3 12 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4324 ordered_query3068 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 45 36 53 49 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4333 ordered_query2465
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) )) scalar056_02)

theorem coefficient_2184_2184 :
    rowColumnCheck integerGrams directData pair2184 2184 = true :=
  row_decoded_column integerGrams directData pair2184 pair2184 2184 pair_query2184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair2184 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2184
    pair2184 53 64 53 64 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2184.permutations pair_query2184.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2184 pair2184 2184 2184 67 3 7 7 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2184 pair_query2184 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 64 64 0 0 53 64 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3604 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3615 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 64
    53 64 67 3 14 14 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3615 ordered_query3615 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 53 64 53 67 3 17 17 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4341
    ordered_query4341 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 53 53 0 0 64 53 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4352 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4341 (by decide +kernel) )) scalar056_13)

theorem coefficient_2184_2196 :
    rowColumnCheck integerGrams directData pair2184 2196 = true :=
  row_decoded_column integerGrams directData pair2184 pair2196 2196 pair_query2196.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2184 pair2196 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2184
    pair2196 53 64 54 63 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2184.permutations pair_query2196.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2184 pair2196 2184 2196 67 3 7 8 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2184 pair_query2196 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 54 63 64 66 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3605 ordered_query4285 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63 54 64 1 1 26 27 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3614 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 63 53 1 1 37 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4342
    ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 63 54 53 66 2 16 15
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4351 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2185_0771 :
    rowColumnCheck integerGrams directData pair2185 771 = true :=
  row_decoded_column integerGrams directData pair2185 pair0771 771 pair_query0771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair0771 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2185 pair0771 53 65 12 45 0 0 0 0 0 pair_query2185.permutations pair_query0771.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2185 pair0771 2185 771 99 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2185 pair_query0771 holo_map099 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12
    45 65 17 1 16 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3563 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0668 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 45 12 65 114 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3596 ordered_query0869 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 12 45 53 114 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4367 ordered_query3068
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 12 53 17 1 38 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4400 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1526 (by decide +kernel) )) scalar065_10)

theorem coefficient_2185_1267 :
    rowColumnCheck integerGrams directData pair2185 1267 = true :=
  row_decoded_column integerGrams directData pair2185 pair1267 1267 pair_query1267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1267 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2185 pair1267 53 65 22 46 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2185.permutations
    pair_query1267.permutations (row_hnum_of_cached_queries integerGrams directData pair2185 pair1267 2185 1267 99 3 7 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2185
    pair_query1267 holo_map099 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 22 46 65 19 2 16 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3573 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 46 22 65 112 3 14 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3597 ordered_query1539 First066Data.first066_mixed_map112
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 22 46 53 112 3 12 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4377 ordered_query3135 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 46 22 53 19 2 26 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4401 ordered_query1527
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) )) scalar056_02)

theorem coefficient_2185_1308 :
    rowColumnCheck integerGrams directData pair2185 1308 = true :=
  row_decoded_column integerGrams directData pair2185 pair1308 1308 pair_query1308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1308 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2185 pair1308 53 65 23 43 0 0 0 0 0 pair_query2185.permutations pair_query1308.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2185 pair1308 2185 1308 99 3 7 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1308 holo_map099 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 23
    43 65 115 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3574 ordered_query2946 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 23 65 16 1 26 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 43 53 16 1 18 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4378 ordered_query2934
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0756 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 43 23 53 115 3 17 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4398 ordered_query1594 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_2185_1473 :
    rowColumnCheck integerGrams directData pair2185 1473 = true :=
  row_decoded_column integerGrams directData pair2185 pair1473 1473 pair_query1473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1473 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2185 pair1473 53 65 27 42 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2185.permutations
    pair_query1473.permutations (row_hnum_of_cached_queries integerGrams directData pair2185 pair1473 2185 1473 99 3 7 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2185
    pair_query1473 holo_map099 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 27 42 65 119 3 10 14 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3578 ordered_query2879 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 42 27 65 20 2 23 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3593 ordered_query1874
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27 42 53 20 2 15 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4382 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 42 27 53 119 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query4397 ordered_query1862 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_01)

theorem coefficient_2185_1511 :
    rowColumnCheck integerGrams directData pair2185 1511 = true :=
  row_decoded_column integerGrams directData pair2185 pair1511 1511 pair_query1511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1511 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2185
    pair1511 53 65 28 41 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2185.permutations pair_query1511.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2185 pair1511 2185 1511 99 3 7 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1511 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 28 41 65 55 3 10 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3579 ordered_query2812 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 28 65 84 2 23 6 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3592 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 41 53 84 2 15 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4383
    ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 41 28 53 55 3 17 3 18
    (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4396 ordered_query1929 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309
    (by decide +kernel) )) scalar056_05)

theorem coefficient_2185_1545 :
    rowColumnCheck integerGrams directData pair2185 1545 = true :=
  row_decoded_column integerGrams directData pair2185 pair1545 1545 pair_query1545.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1545 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2185 pair1545 53 65 29 37 0 0 0 0 0 pair_query2185.permutations pair_query1545.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2185 pair1545 2185 1545 99 3 7 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1545 holo_map099 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 29
    37 65 51 2 16 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3580 ordered_query2544 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 37 29 65 80 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query2008 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 29 37 53 80 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4384 ordered_query2532
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 29 53 51 2 25 7 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4392 ordered_query1996 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )) scalar065_10)

theorem coefficient_2185_1790 :
    rowColumnCheck integerGrams directData pair2185 1790 = true :=
  row_decoded_column integerGrams directData pair2185 pair1790 1790 pair_query1790.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair1790 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2185
    pair1790 53 65 36 44 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2185.permutations pair_query1790.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2185 pair1790 2185 1790 99 3 7 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2185 pair_query1790 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 36 44 65 49 2 16 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3587 ordered_query3013 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 44
    36 65 82 3 14 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3595 ordered_query2477 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 36 44 53 82 3 12 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4391 ordered_query3001 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0233 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 44 36 53 49 2 26 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4399 ordered_query2465 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0735 (by decide +kernel) )) scalar056_06)

theorem coefficient_2185_2185 :
    rowColumnCheck integerGrams directData pair2185 2185 = true :=
  row_decoded_column integerGrams directData pair2185 pair2185 2185 pair_query2185.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair2185 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2185
    pair2185 53 65 53 65 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2185.permutations pair_query2185.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2185 pair2185 2185 2185 99 3 7 7 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2185 pair_query2185 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 65 65 0 0 53 65 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3604 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 65
    53 65 99 3 14 14 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3616 ordered_query3616 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 53 65 53 99 3 17 17 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4408
    ordered_query4408 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 53 53 0 0 65 53 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4420 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4408 (by decide +kernel) )) scalar056_13)

theorem coefficient_2185_2208 :
    rowColumnCheck integerGrams directData pair2185 2208 = true :=
  row_decoded_column integerGrams directData pair2185 pair2208 2208 pair_query2208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2185 pair2208 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2185
    pair2208 53 65 55 63 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2185.permutations pair_query2208.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2185 pair2208 2185 2208 99 3 7 8 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2185 pair_query2208 holo_map099
    holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 63 65 98 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3606 ordered_query4286 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63 55 65 1 1 26 28 40 1 1
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3614 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 63 53 1 1 38 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4410
    ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 63 55 53 98 2 16 15
    28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4418 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463
    (by decide +kernel) )) scalar056_07)

theorem coefficient_2186_0772 :
    rowColumnCheck integerGrams directData pair2186 772 = true :=
  row_decoded_column integerGrams directData pair2186 pair0772 772 pair_query0772.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair0772 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2186 pair0772 53 66 12 46 0 0 0 0 0 pair_query2186.permutations pair_query0772.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2186 pair0772 2186 772 97 3 7 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2186 pair_query0772 holo_map097 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12
    46 66 17 1 16 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3563 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0669 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 46 12 66 112 3 14 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3597 ordered_query0870 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 12 46 53 112 3 11 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4434 ordered_query3135
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 12 53 17 1 39 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4468 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1566 (by decide +kernel) )) scalar065_10)

theorem coefficient_2186_1266 :
    rowColumnCheck integerGrams directData pair2186 1266 = true :=
  row_decoded_column integerGrams directData pair2186 pair1266 1266 pair_query1266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1266 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2186
    pair1266 53 66 22 45 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query2186.permutations pair_query1266.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2186 pair1266 2186 1266 97 3 7 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1266 holo_map097
    holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 22 45 66 19 2 16 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query3573 ordered_query3081 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 45
    22 66 114 3 14 5 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3596 ordered_query1540 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 22 45 53 114 3 13 17 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4444 ordered_query3068 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 45 22 53 19 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4467 ordered_query1527 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) )) scalar056_06)

theorem coefficient_2186_1552 :
    rowColumnCheck integerGrams directData pair2186 1552 = true :=
  row_decoded_column integerGrams directData pair2186 pair1552 1552 pair_query1552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1552 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2186 pair1552 53 66 29 44 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query2186.permutations
    pair_query1552.permutations (row_hnum_of_cached_queries integerGrams directData pair2186 pair1552 2186 1552 97 3 7 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2186
    pair_query1552 holo_map097 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 29 44 66 51 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3580 ordered_query3014 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 44 29 66 82 3 14 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3595 ordered_query2009 First066Data.first066_mixed_map082
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 29 44 53 82 3 13 17 18 1 (-1) 23290947369021169875057275970
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4451 ordered_query3001 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 44 29 53 51 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4466 ordered_query1996
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) )) scalar056_02)

theorem coefficient_2186_1588 :
    rowColumnCheck integerGrams directData pair2186 1588 = true :=
  row_decoded_column integerGrams directData pair2186 pair1588 1588 pair_query1588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1588 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2186 pair1588 53 66 30 43 0 0 0 0 0 pair_query2186.permutations pair_query1588.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2186 pair1588 2186 1588 97 3 7 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1588 holo_map097 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 30
    43 66 113 3 8 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3581 ordered_query2947 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 30 66 16 1 26 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 43 53 16 1 19 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4452 ordered_query2934
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0796 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 43 30 53 113 3 17 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4465 ordered_query2063 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0307 (by decide +kernel) )) scalar065_10)

theorem coefficient_2186_1725 :
    rowColumnCheck integerGrams directData pair2186 1725 = true :=
  row_decoded_column integerGrams directData pair2186 pair1725 1725 pair_query1725.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1725 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2186 pair1725 53 66 34 42 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query2186.permutations
    pair_query1725.permutations (row_hnum_of_cached_queries integerGrams directData pair2186 pair1725 2186 1725 97 3 7 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query2186
    pair_query1725 holo_map097 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 34 42 66 117 3 10 14 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3585 ordered_query2880 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 42 34 66 20 2 23 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3593 ordered_query2344
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 34 42 53 20 2 16 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4456 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 42 34 53 117 3 17 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query4464 ordered_query2331 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_01)

theorem coefficient_2186_1756 :
    rowColumnCheck integerGrams directData pair2186 1756 = true :=
  row_decoded_column integerGrams directData pair2186 pair1756 1756 pair_query1756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1756 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2186
    pair1756 53 66 35 41 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query2186.permutations pair_query1756.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2186 pair1756 2186 1756 97 3 7 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1756 holo_map097
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 35 41 66 53 3 10 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query3586 ordered_query2813 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41
    35 66 84 2 23 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3592 ordered_query2411 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 35 41 53 84 2 16 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query4457 ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0474 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 41 35 53 53 3 17 3 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4463 ordered_query2398 First066Data.first066_mixed_map053
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0309 (by decide +kernel) )) scalar056_05)

theorem coefficient_2186_1783 :
    rowColumnCheck integerGrams directData pair2186 1783 = true :=
  row_decoded_column integerGrams directData pair2186 pair1783 1783 pair_query1783.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair1783 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2186 pair1783 53 66 36 37 0 0 0 0 0 pair_query2186.permutations pair_query1783.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2186 pair1783 2186 1783 97 3 7 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query2186 pair_query1783 holo_map097 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 36
    37 66 49 2 16 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3587 ordered_query2545 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 37 36 66 80 2 21 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query2478 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 36 37 53 80 2 16 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4458 ordered_query2532
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 36 53 49 2 25 7 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4459 ordered_query2465 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )) scalar065_10)

theorem coefficient_2186_2186 :
    rowColumnCheck integerGrams directData pair2186 2186 = true :=
  row_decoded_column integerGrams directData pair2186 pair2186 2186 pair_query2186.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair2186 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2186
    pair2186 53 66 53 66 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query2186.permutations pair_query2186.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2186 pair2186 2186 2186 97 3 7 7 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query2186 pair_query2186 holo_map097
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 66 66 0 0 53 66 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query3604 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 66
    53 66 97 3 14 14 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3617 ordered_query3617 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 53 66 53 97 3 17 17 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4475 ordered_query4475 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 66 53 53 0 0 66 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4488 ordered_query3604 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4475 (by decide +kernel) )) scalar056_13)

theorem coefficient_2186_2219 :
    rowColumnCheck integerGrams directData pair2186 2219 = true :=
  row_decoded_column integerGrams directData pair2186 pair2219 2219 pair_query2219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2186 pair2219 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2186
    pair2219 53 66 56 63 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query2186.permutations pair_query2219.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2186 pair2219 2186 2219 97 3 7 8 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query2186 pair_query2219 holo_map097
    holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 56 63 66 96 2 6 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
    ordered_query3607 ordered_query4287 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63
    56 66 1 1 26 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3614 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 63 53 1 1 39 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1596 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 63 56 53 96 2 16 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4485 ordered_query3805 First066Data.first066_mixed_map096
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463 (by decide +kernel) )) scalar056_07)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
