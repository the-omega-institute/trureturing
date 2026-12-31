/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch002.coefficient_2074_0012
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2074_0012 :
    rowColumnCheck integerGrams directData pair2074 12 = true :=
  row_decoded_column integerGrams directData pair2074 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0012 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2074 pair0012 47 53 0 12 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2074.permutations
    pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData pair2074 pair0012 2074 12 64 1 8 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2074
    pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 12 53 17 1 10 6 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0406 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 12 0 53 81 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3161 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 12 47 81 2 17 1 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query3551 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    12 0 47 17 1 16 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3563 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0640 (by decide +kernel) )) scalar057_05)

theorem coefficient_2074_0079 :
    rowColumnCheck integerGrams directData pair2074 79 = true :=
  row_decoded_column integerGrams directData pair2074 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0079 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074
    pair0079 47 53 1 13 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2074.permutations pair_query0079.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2074 pair0079 2074 79 64 1 8 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2074 pair_query0079 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 13 53 25 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3150 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13 1 53 89 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3162 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 1 13 47 89 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3552 ordered_query0918 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 1 47 25 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3564 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2074_0145 :
    rowColumnCheck integerGrams directData pair2074 145 = true :=
  row_decoded_column integerGrams directData pair2074 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0145 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074
    pair0145 47 53 2 14 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2074.permutations pair_query0145.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2074 pair0145 2074 145 64 1 8 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2074 pair_query0145 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 14 53 153 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3151 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14 2 53 217 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3163 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 2 14 47 217 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3553 ordered_query0985 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 2 47 153 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3565 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2074_0210 :
    rowColumnCheck integerGrams directData pair2074 210 = true :=
  row_decoded_column integerGrams directData pair2074 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0210 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074
    pair0210 47 53 3 15 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2074.permutations pair_query0210.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2074 pair0210 2074 210 64 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2074 pair_query0210 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 15 53 145 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3152 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 3 53 209 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3164 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 3 15 47 209 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3554 ordered_query1052 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 3 47 145 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3566 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2074_0266 :
    rowColumnCheck integerGrams directData pair2074 266 = true :=
  row_decoded_column integerGrams directData pair2074 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair0266 47 53 4 8 0 0 0 0 0 pair_query2074.permutations pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair0266 2074 266 64 1 8 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    4 8 53 21 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3153 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 8 4 53 85 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3157 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 8 47 85 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 4 47 21 2 19 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query0315 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_2074_0329 :
    rowColumnCheck integerGrams directData pair2074 329 = true :=
  row_decoded_column integerGrams directData pair2074 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair0329 47 53 5 9 0 0 0 0 0 pair_query2074.permutations pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair0329 2074 329 64 1 8 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    5 9 53 29 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3154 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 9 5 53 93 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3158 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 5 9 47 93 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3556 ordered_query0650 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 5 47 29 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3560 ordered_query0382 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2074_0391 :
    rowColumnCheck integerGrams directData pair2074 391 = true :=
  row_decoded_column integerGrams directData pair2074 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0391 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair0391 47 53 6 10 0 0 0 0 0 pair_query2074.permutations pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair0391 2074 391 64 1 8 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    6 10 53 157 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3155 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 10 6 53 221 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3159 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 10 47 221 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3557 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 6 47 157 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3561 ordered_query0449 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2074_0452 :
    rowColumnCheck integerGrams directData pair2074 452 = true :=
  row_decoded_column integerGrams directData pair2074 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0452 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair0452 47 53 7 11 0 0 0 0 0 pair_query2074.permutations pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair0452 2074 452 64 1 8 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    7 11 53 149 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3156 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 11 7 53 213 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3160 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 11 47 213 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3558 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 7 47 149 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3562 ordered_query0516 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2074_0958 :
    rowColumnCheck integerGrams directData pair2074 958 = true :=
  row_decoded_column integerGrams directData pair2074 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair0958 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074
    pair0958 47 53 16 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2074.permutations pair_query0958.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2074 pair0958 2074 958 64 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2074 pair_query0958 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 22 53 19 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3165 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 22
    16 53 83 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3171 ordered_query1125 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 16 22 47 83 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3567
    ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 22 16 47 19 2 16 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3573 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2074_1151 :
    rowColumnCheck integerGrams directData pair2074 1151 = true :=
  row_decoded_column integerGrams directData pair2074 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair1151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair1151 47 53 20 21 0 0 0 0 0 pair_query2074.permutations pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair1151 2074 1151 64 1 8 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 20 21 53 23 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3169 ordered_query1460 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 21 20 53 87 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query1393 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 21 47 87 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3571 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 21 20 47 23 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3572 ordered_query1387 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2074_1294 :
    rowColumnCheck integerGrams directData pair2074 1294 = true :=
  row_decoded_column integerGrams directData pair2074 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair1294 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074
    pair1294 47 53 23 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2074.permutations pair_query1294.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2074 pair1294 2074 1294 64 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2074 pair_query1294 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 29 53 51 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3172 ordered_query1996 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 29
    23 53 115 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3178 ordered_query1594 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 23 29 47 115 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3574
    ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 29 23 47 51 2 16 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3580 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2074_1459 :
    rowColumnCheck integerGrams directData pair2074 1459 = true :=
  row_decoded_column integerGrams directData pair2074 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair1459 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair1459 47 53 27 28 0 0 0 0 0 pair_query2074.permutations pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair1459 2074 1459 64 1 8 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 27 28 53 55 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3176 ordered_query1929 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 28 27 53 119 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3177 ordered_query1862 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 27 28 47 119 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3578 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 28 27 47 55 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3579 ordered_query1856 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2074_1581 :
    rowColumnCheck integerGrams directData pair2074 1581 = true :=
  row_decoded_column integerGrams directData pair2074 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair1581 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074
    pair1581 47 53 30 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2074.permutations pair_query1581.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2074 pair1581 2074 1581 64 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2074 pair_query1581 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 36 53 49 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3179 ordered_query2465 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 36
    30 53 113 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3185 ordered_query2063 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 30 36 47 113 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3581 ordered_query2459 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 36
    30 47 49 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3587 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2074_1718 :
    rowColumnCheck integerGrams directData pair2074 1718 = true :=
  row_decoded_column integerGrams directData pair2074 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair1718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair1718 47 53 34 35 0 0 0 0 0 pair_query2074.permutations pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair1718 2074 1718 64 1 8 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 34 35 53 53 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3183 ordered_query2398 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 35 34 53 117 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3184 ordered_query2331 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 34 35 47 117 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3585 ordered_query2392
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 35 34 47 53 3 10 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3586 ordered_query2325 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2074_1819 :
    rowColumnCheck integerGrams directData pair2074 1819 = true :=
  row_decoded_column integerGrams directData pair2074 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair1819 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2074 pair1819 47 53 37 43 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2074.permutations
    pair_query1819.permutations (row_hnum_of_cached_queries integerGrams directData pair2074 pair1819 2074 1819 64 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2074
    pair_query1819 holo_map064 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 43 53 16 1 20 36 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3186 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0836 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 37 53 80 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3192 ordered_query2532
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 43 47 80 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3588 ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 43 37 47 16 1 26 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3594 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1070 (by decide +kernel) )) scalar057_01)

theorem coefficient_2074_1928 :
    rowColumnCheck integerGrams directData pair2074 1928 = true :=
  row_decoded_column integerGrams directData pair2074 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair1928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair1928 47 53 41 42 0 0 0 0 0 pair_query2074.permutations pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair1928 2074 1928 64 1 8 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 41 42 53 20 2 20 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 41 53 84 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query2800 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 42 47 84 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3592 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42
    41 47 20 2 23 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3593 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2074_2074 :
    rowColumnCheck integerGrams directData pair2074 2074 = true :=
  row_decoded_column integerGrams directData pair2074 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair2074 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2074 pair2074 47 53 47 53 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2074.permutations
    pair_query2074.permutations (row_hnum_of_cached_queries integerGrams directData pair2074 pair2074 2074 2074 64 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2074
    pair_query2074 holo_map064 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 53 53 0 0 47 53 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3202 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 53 47 53 64 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3202 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 53 47 64 1 18 18 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query3598 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    53 47 47 0 0 53 47 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3604 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3598 (by decide +kernel) )) scalar057_06)

theorem coefficient_2074_2143 :
    rowColumnCheck integerGrams directData pair2074 2143 = true :=
  row_decoded_column integerGrams directData pair2074 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair2143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair2143 47 53 51 52 0 0 0 0 0 pair_query2074.permutations pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair2143 2074 2143 64 1 8 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 51 52 53 4 1 8 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0348 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 52 51 53 68 1 8 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 52 47 68 1 38 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 51 47 4 1 38 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query3464 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) )) scalar065_10)

theorem coefficient_2074_2229 :
    rowColumnCheck integerGrams directData pair2074 2229 = true :=
  row_decoded_column integerGrams directData pair2074 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair2229 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2074 pair2229 47 53 57 63 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2074.permutations
    pair_query2229.permutations (row_hnum_of_cached_queries integerGrams directData pair2074 pair2229 2074 2229 64 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2074
    pair_query2229 holo_map064 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 63 53 1 1 20 36 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0836 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 63 57 53 65 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3212 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 57 63 47 65 2 21 25 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query3608 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    63 57 47 1 1 26 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3614 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1070 (by decide +kernel) )) scalar057_01)

theorem coefficient_2074_2258 :
    rowColumnCheck integerGrams directData pair2074 2258 = true :=
  row_decoded_column integerGrams directData pair2074 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2074 pair2258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2074 pair2258 47 53 61 62 0 0 0 0 0 pair_query2074.permutations pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2074 pair2258 2074 2258 64 1 8 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2074 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 61 62 53 5 2 20 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3210 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 62 61 53 69 2 20 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3211 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 61 62 47 69 2 23 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3612 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 61 47 5 2 23 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3613 ordered_query4134 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_0016 :
    rowColumnCheck integerGrams directData pair2075 16 = true :=
  row_decoded_column integerGrams directData pair2075 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0016 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2075 pair0016 47 54 0 16 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2075.permutations
    pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData pair2075 pair0016 2075 16 2 1 8 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2075
    pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 16 54 17 1 10 7 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 16 0 54 19 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3165 ordered_query0054 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 0 16 47 19 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3618 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 54 16 0 47 17 1 17 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3634 ordered_query0047
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0680 (by decide +kernel) )) scalar057_05)

theorem coefficient_2075_0083 :
    rowColumnCheck integerGrams directData pair2075 83 = true :=
  row_decoded_column integerGrams directData pair2075 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0083 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075
    pair0083 47 54 1 17 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2075.permutations pair_query0083.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2075 pair0083 2075 83 2 1 8 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2075 pair_query0083 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 17 54 25 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3150 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 17 1 54 27 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3166 ordered_query0121 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 54 1 17 47 27 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3619 ordered_query1186 mixed_map027
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 1 47 25 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3635 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2075_0149 :
    rowColumnCheck integerGrams directData pair2075 149 = true :=
  row_decoded_column integerGrams directData pair2075 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0149 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075
    pair0149 47 54 2 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2075.permutations pair_query0149.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2075 pair0149 2075 149 2 1 8 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2075 pair_query0149 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 18 54 153 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3151 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 18 2 54 155 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3167 ordered_query0188 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 54 2 18 47 155 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3620 ordered_query1253 mixed_map155
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 2 47 153 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3636 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2075_0214 :
    rowColumnCheck integerGrams directData pair2075 214 = true :=
  row_decoded_column integerGrams directData pair2075 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0214 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075
    pair0214 47 54 3 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2075.permutations pair_query0214.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2075 pair0214 2075 214 2 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2075 pair_query0214 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 19 54 145 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3152 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 19 3 54 147 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3168 ordered_query0255 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 54 3 19 47 147 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3621 ordered_query1320 mixed_map147
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 3 47 145 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3637 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2075_0278 :
    rowColumnCheck integerGrams directData pair2075 278 = true :=
  row_decoded_column integerGrams directData pair2075 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0278 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075
    pair0278 47 54 4 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2075.permutations pair_query0278.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2075 pair0278 2075 278 2 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2075 pair_query0278 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 20 54 21 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3153 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 20 4 54 23 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3169 ordered_query0322 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 54 4 20 47 23 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3622 ordered_query1387 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 4 47 21 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3638 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2075_0521 :
    rowColumnCheck integerGrams directData pair2075 521 = true :=
  row_decoded_column integerGrams directData pair2075 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0521 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075
    pair0521 47 54 8 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2075.permutations pair_query0521.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2075 pair0521 2075 521 2 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2075 pair_query0521 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 21 54 85 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3157 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21 8 54 87 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3170 ordered_query0590 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 54 8 21 47 87 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3626 ordered_query1454 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 8 47 85 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3639 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2075_0748 :
    rowColumnCheck integerGrams directData pair2075 748 = true :=
  row_decoded_column integerGrams directData pair2075 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0748 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075
    pair0748 47 54 12 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2075.permutations pair_query0748.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2075 pair0748 2075 748 2 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2075 pair_query0748 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 22 54 81 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3161 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 22 12 54 83 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3171 ordered_query0858 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 54 12 22 47 83 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3630 ordered_query1521 mixed_map083
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 12 47 81 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3640 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2075_1295 :
    rowColumnCheck integerGrams directData pair2075 1295 = true :=
  row_decoded_column integerGrams directData pair2075 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair1295 47 54 23 30 0 0 0 0 0 pair_query2075.permutations pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair1295 2075 1295 2 1 8 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23
    30 54 51 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3172 ordered_query2064 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 30 23 54 49 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3179 ordered_query1595 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 23 30 47 49 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3641 ordered_query2057
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 30 23 47 51 2 18 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3648 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_1339 :
    rowColumnCheck integerGrams directData pair2075 1339 = true :=
  row_decoded_column integerGrams directData pair2075 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair1339 47 54 24 31 0 0 0 0 0 pair_query2075.permutations pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair1339 2075 1339 2 1 8 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 24
    31 54 59 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3173 ordered_query2131 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 31 24 54 57 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3180 ordered_query1662 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 24 31 47 57 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3642 ordered_query2124
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 31 24 47 59 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3649 ordered_query1655 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_1382 :
    rowColumnCheck integerGrams directData pair2075 1382 = true :=
  row_decoded_column integerGrams directData pair2075 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair1382 47 54 25 32 0 0 0 0 0 pair_query2075.permutations pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair1382 2075 1382 2 1 8 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 25
    32 54 187 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3174 ordered_query2198 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 32 25 54 185 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3181 ordered_query1729 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 25 32 47 185 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3643 ordered_query2191
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 32 25 47 187 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3650 ordered_query1722 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_1424 :
    rowColumnCheck integerGrams directData pair2075 1424 = true :=
  row_decoded_column integerGrams directData pair2075 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair1424 47 54 26 33 0 0 0 0 0 pair_query2075.permutations pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair1424 2075 1424 2 1 8 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 26
    33 54 179 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3175 ordered_query2265 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 33 26 54 177 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3182 ordered_query1796 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 26 33 47 177 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3644 ordered_query2258
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 33 26 47 179 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3651 ordered_query1789 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_1465 :
    rowColumnCheck integerGrams directData pair2075 1465 = true :=
  row_decoded_column integerGrams directData pair2075 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair1465 47 54 27 34 0 0 0 0 0 pair_query2075.permutations pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair1465 2075 1465 2 1 8 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 27
    34 54 55 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3176 ordered_query2332 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 34 27 54 53 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3183 ordered_query1863 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 27 34 47 53 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3645 ordered_query2325
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 34 27 47 55 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3652 ordered_query1856 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_1505 :
    rowColumnCheck integerGrams directData pair2075 1505 = true :=
  row_decoded_column integerGrams directData pair2075 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1505 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair1505 47 54 28 35 0 0 0 0 0 pair_query2075.permutations pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair1505 2075 1505 2 1 8 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 28
    35 54 119 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3177 ordered_query2399 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 35 28 54 117 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3184 ordered_query1930 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 28 35 47 117 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3646 ordered_query2392
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 35 28 47 119 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3653 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_1544 :
    rowColumnCheck integerGrams directData pair2075 1544 = true :=
  row_decoded_column integerGrams directData pair2075 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair1544 47 54 29 36 0 0 0 0 0 pair_query2075.permutations pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair1544 2075 1544 2 1 8 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 29
    36 54 115 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3178 ordered_query2466 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 36 29 54 113 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3185 ordered_query1997 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 29 36 47 113 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3647 ordered_query2459
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 36 29 47 115 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3654 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_1820 :
    rowColumnCheck integerGrams directData pair2075 1820 = true :=
  row_decoded_column integerGrams directData pair2075 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1820 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2075 pair1820 47 54 37 44 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2075.permutations
    pair_query1820.permutations (row_hnum_of_cached_queries integerGrams directData pair2075 pair1820 2075 1820 2 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2075
    pair_query1820 holo_map002 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 44 54 16 1 20 37 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3186 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0837 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 44 37 54 18 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3193 ordered_query2533
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 37 44 47 18 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3655 ordered_query2995 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 37 47 16 1 27 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3662 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1110 (by decide +kernel) )) scalar057_01)

theorem coefficient_2075_2026 :
    rowColumnCheck integerGrams directData pair2075 2026 = true :=
  row_decoded_column integerGrams directData pair2075 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair2026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair2026 47 54 45 46 0 0 0 0 0 pair_query2075.permutations pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair2026 2075 2026 2 1 8 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 45
    46 54 50 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3194 ordered_query3136 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 46 45 54 48 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query3069 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 45 46 47 48 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3663 ordered_query3129
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 46 45 47 50 2 22 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3664 ordered_query3062 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_2075 :
    rowColumnCheck integerGrams directData pair2075 2075 = true :=
  row_decoded_column integerGrams directData pair2075 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair2075 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2075 pair2075 47 54 47 54 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2075.permutations
    pair_query2075.permutations (row_hnum_of_cached_queries integerGrams directData pair2075 pair2075 2075 2075 2 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2075
    pair_query2075 holo_map002 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 54 54 0 0 47 54 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3203 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 54 47 54 2 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3203 ordered_query3203 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 47 54 47 2 1 18 18 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3665 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 54 54 47 47 0 0 54 47 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3672 ordered_query3196
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3665 (by decide +kernel) )) scalar057_06)

theorem coefficient_2075_2201 :
    rowColumnCheck integerGrams directData pair2075 2201 = true :=
  row_decoded_column integerGrams directData pair2075 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair2201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair2201 47 54 55 56 0 0 0 0 0 pair_query2075.permutations pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair2201 2075 2201 2 1 8 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 55
    56 54 34 1 8 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3204 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0358 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 56 55 54 32 1 8 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3205 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 56 47 32 1 38 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3673 ordered_query3799
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 56 55 47 34 1 28 18 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3674 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1138 (by decide +kernel) )) scalar065_10)

theorem coefficient_2075_2230 :
    rowColumnCheck integerGrams directData pair2075 2230 = true :=
  row_decoded_column integerGrams directData pair2075 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair2230 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2075 pair2230 47 54 57 64 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2075.permutations
    pair_query2230.permutations (row_hnum_of_cached_queries integerGrams directData pair2075 pair2230 2075 2230 2 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2075
    pair_query2230 holo_map002 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 64 54 1 1 20 37 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0837 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 64 57 54 3 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3213 ordered_query3873 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 57 64 47 3 2 21 25 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3675 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 54 64 57 47 1 1 27 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3682 ordered_query3866
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1110 (by decide +kernel) )) scalar057_01)

theorem coefficient_2075_2276 :
    rowColumnCheck integerGrams directData pair2075 2276 = true :=
  row_decoded_column integerGrams directData pair2075 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair2276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2075 pair2276 47 54 65 66 0 0 0 0 0 pair_query2075.permutations pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2075 pair2276 2075 2276 2 1 8 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2075 pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 65
    66 54 35 2 20 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3214 ordered_query4476 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 66 65 54 33 2 20 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3215 ordered_query4409 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 65 66 47 33 2 23 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3683 ordered_query4469
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 66 65 47 35 2 22 25 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3684 ordered_query4402 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_0023 :
    rowColumnCheck integerGrams directData pair2076 23 = true :=
  row_decoded_column integerGrams directData pair2076 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0023 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2076 pair0023 47 55 0 23 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2076.permutations
    pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData pair2076 pair0023 2076 23 34 1 8 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2076
    pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 23 55 17 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 23 0 55 51 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3172 ordered_query0055 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 0 23 47 51 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3685 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 55 23 0 47 17 1 18 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3708 ordered_query0047
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720 (by decide +kernel) )) scalar057_05)

theorem coefficient_2076_0090 :
    rowColumnCheck integerGrams directData pair2076 90 = true :=
  row_decoded_column integerGrams directData pair2076 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0090 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076
    pair0090 47 55 1 24 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2076.permutations pair_query0090.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2076 pair0090 2076 90 34 1 8 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0090 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 24 55 25 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3150 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 24 1 55 59 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3173 ordered_query0122 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 55 1 24 47 59 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3686 ordered_query1655 mixed_map059
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 1 47 25 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3709 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2076_0156 :
    rowColumnCheck integerGrams directData pair2076 156 = true :=
  row_decoded_column integerGrams directData pair2076 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0156 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076
    pair0156 47 55 2 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2076.permutations pair_query0156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2076 pair0156 2076 156 34 1 8 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0156 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 25 55 153 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3151 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 25 2 55 187 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3174 ordered_query0189 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 55 2 25 47 187 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3687 ordered_query1722 mixed_map187
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 2 47 153 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3710 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2076_0221 :
    rowColumnCheck integerGrams directData pair2076 221 = true :=
  row_decoded_column integerGrams directData pair2076 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0221 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076
    pair0221 47 55 3 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2076.permutations pair_query0221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2076 pair0221 2076 221 34 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0221 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 26 55 145 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3152 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 26 3 55 179 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3175 ordered_query0256 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 55 3 26 47 179 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3688 ordered_query1789 mixed_map179
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 3 47 145 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3711 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2076_0285 :
    rowColumnCheck integerGrams directData pair2076 285 = true :=
  row_decoded_column integerGrams directData pair2076 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0285 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076
    pair0285 47 55 4 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2076.permutations pair_query0285.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2076 pair0285 2076 285 34 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0285 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 27 55 21 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3153 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 27 4 55 55 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3176 ordered_query0323 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 55 4 27 47 55 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3689 ordered_query1856 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 4 47 21 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3712 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2076_0528 :
    rowColumnCheck integerGrams directData pair2076 528 = true :=
  row_decoded_column integerGrams directData pair2076 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0528 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076
    pair0528 47 55 8 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2076.permutations pair_query0528.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2076 pair0528 2076 528 34 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0528 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 28 55 85 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3157 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 28 8 55 119 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3177 ordered_query0591 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 55 8 28 47 119 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3693 ordered_query1923 mixed_map119
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 8 47 85 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3713 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2076_0755 :
    rowColumnCheck integerGrams directData pair2076 755 = true :=
  row_decoded_column integerGrams directData pair2076 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0755 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076
    pair0755 47 55 12 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2076.permutations pair_query0755.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2076 pair0755 2076 755 34 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0755 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 29 55 81 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3161 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 29 12 55 115 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3178 ordered_query0859 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 55 12 29 47 115 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3697 ordered_query1990 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 12 47 81 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3714 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2076_0966 :
    rowColumnCheck integerGrams directData pair2076 966 = true :=
  row_decoded_column integerGrams directData pair2076 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0966 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair0966 47 55 16 30 0 0 0 0 0 pair_query2076.permutations pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair0966 2076 966 34 1 8 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    16 30 55 19 2 10 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3165 ordered_query2065 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 30 16 55 49 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3179 ordered_query1127 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 16 30 47 49 2 18 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3701 ordered_query2057
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 30 16 47 19 2 18 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3715 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_1017 :
    rowColumnCheck integerGrams directData pair2076 1017 = true :=
  row_decoded_column integerGrams directData pair2076 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair1017 47 55 17 31 0 0 0 0 0 pair_query2076.permutations pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair1017 2076 1017 34 1 8 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 17 31 55 27 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3166 ordered_query2132 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 31 17 55 57 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3180 ordered_query1194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 17 31 47 57 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3702 ordered_query2124
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 31 17 47 27 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3716 ordered_query1186 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_1067 :
    rowColumnCheck integerGrams directData pair2076 1067 = true :=
  row_decoded_column integerGrams directData pair2076 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair1067 47 55 18 32 0 0 0 0 0 pair_query2076.permutations pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair1067 2076 1067 34 1 8 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 18 32 55 155 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3167 ordered_query2199 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 32 18 55 185 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3181 ordered_query1261 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 18 32 47 185 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3703 ordered_query2191
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 32 18 47 155 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3717 ordered_query1253 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_1116 :
    rowColumnCheck integerGrams directData pair2076 1116 = true :=
  row_decoded_column integerGrams directData pair2076 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair1116 47 55 19 33 0 0 0 0 0 pair_query2076.permutations pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair1116 2076 1116 34 1 8 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 19 33 55 147 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3168 ordered_query2266 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 33 19 55 177 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3182 ordered_query1328 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 19 33 47 177 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3704 ordered_query2258
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 33 19 47 147 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3718 ordered_query1320 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_1164 :
    rowColumnCheck integerGrams directData pair2076 1164 = true :=
  row_decoded_column integerGrams directData pair2076 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair1164 47 55 20 34 0 0 0 0 0 pair_query2076.permutations pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair1164 2076 1164 34 1 8 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 20 34 55 23 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3169 ordered_query2333 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 34 20 55 53 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3183 ordered_query1395 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 20 34 47 53 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3705 ordered_query2325
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 34 20 47 23 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3719 ordered_query1387 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_1211 :
    rowColumnCheck integerGrams directData pair2076 1211 = true :=
  row_decoded_column integerGrams directData pair2076 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair1211 47 55 21 35 0 0 0 0 0 pair_query2076.permutations pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair1211 2076 1211 34 1 8 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 21 35 55 87 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query2400 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 35 21 55 117 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3184 ordered_query1462 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 21 35 47 117 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3706 ordered_query2392
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 35 21 47 87 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3720 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_1257 :
    rowColumnCheck integerGrams directData pair2076 1257 = true :=
  row_decoded_column integerGrams directData pair2076 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair1257 47 55 22 36 0 0 0 0 0 pair_query2076.permutations pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair1257 2076 1257 34 1 8 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 22 36 55 83 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query2467 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 36 22 55 113 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3185 ordered_query1529 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 22 36 47 113 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3707 ordered_query2459
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 36 22 47 83 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3721 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_1821 :
    rowColumnCheck integerGrams directData pair2076 1821 = true :=
  row_decoded_column integerGrams directData pair2076 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1821 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2076 pair1821 47 55 37 45 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2076.permutations
    pair_query1821.permutations (row_hnum_of_cached_queries integerGrams directData pair2076 pair1821 2076 1821 34 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2076
    pair_query1821 holo_map034 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 45 55 16 1 20 38 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3186 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0838 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 45 37 55 50 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3194 ordered_query2534
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 37 45 47 50 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3722 ordered_query3062 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 37 47 16 1 28 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3730 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1150 (by decide +kernel) )) scalar057_01)

theorem coefficient_2076_2004 :
    rowColumnCheck integerGrams directData pair2076 2004 = true :=
  row_decoded_column integerGrams directData pair2076 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair2004 47 55 44 46 0 0 0 0 0 pair_query2076.permutations pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair2004 2076 2004 34 1 8 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 44 46 55 18 2 20 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query3137 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 46 44 55 48 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query3003 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 44 46 47 48 2 22 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3729 ordered_query3129 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 46
    44 47 18 2 22 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3731 ordered_query2995 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2076_2076 :
    rowColumnCheck integerGrams directData pair2076 2076 = true :=
  row_decoded_column integerGrams directData pair2076 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2076 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2076 pair2076 47 55 47 55 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2076.permutations
    pair_query2076.permutations (row_hnum_of_cached_queries integerGrams directData pair2076 pair2076 2076 2076 34 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2076
    pair_query2076 holo_map034 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 55 55 0 0 47 55 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3204 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 55 47 55 34 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3204 ordered_query3204 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 55 47 34 1 18 18 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3732 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 55 55 47 47 0 0 55 47 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3740 ordered_query3196
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3732 (by decide +kernel) )) scalar057_06)

theorem coefficient_2076_2189 :
    rowColumnCheck integerGrams directData pair2076 2189 = true :=
  row_decoded_column integerGrams directData pair2076 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair2189 47 55 54 56 0 0 0 0 0 pair_query2076.permutations pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair2189 2076 2189 34 1 8 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 54 56 55 2 1 8 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3203 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0358 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 56 54 55 32 1 8 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3205 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 56 47 32 1 28 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3739 ordered_query3799
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 54 47 2 1 28 18 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3741 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1138 (by decide +kernel) )) scalar065_10)

theorem coefficient_2076_2231 :
    rowColumnCheck integerGrams directData pair2076 2231 = true :=
  row_decoded_column integerGrams directData pair2076 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2231 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2076 pair2231 47 55 57 65 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2076.permutations
    pair_query2231.permutations (row_hnum_of_cached_queries integerGrams directData pair2076 pair2231 2076 2231 34 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2076
    pair_query2231 holo_map034 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 65 55 1 1 20 38 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0838 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 65 57 55 35 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3214 ordered_query3874 First066Data.first066_mixed_map035
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 57 65 47 35 2 21 25 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3742 ordered_query4402 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 55 65 57 47 1 1 28 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3750 ordered_query3866
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1150 (by decide +kernel) )) scalar057_01)

theorem coefficient_2076_2274 :
    rowColumnCheck integerGrams directData pair2076 2274 = true :=
  row_decoded_column integerGrams directData pair2076 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2076 pair2274 47 55 64 66 0 0 0 0 0 pair_query2076.permutations pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2076 pair2274 2076 2274 34 1 8 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2076 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 64 66 55 3 2 20 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3213 ordered_query4477 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 66 64 55 33 2 20 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3215 ordered_query4343 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 64 66 47 33 2 22 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3749 ordered_query4469
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 66 64 47 3 2 22 25 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3751 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_0030 :
    rowColumnCheck integerGrams directData pair2077 30 = true :=
  row_decoded_column integerGrams directData pair2077 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair0030 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2077 pair0030 47 56 0 30 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2077.permutations
    pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData pair2077 pair0030 2077 30 32 1 8 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2077
    pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 30 56 17 1 10 9 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0409 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 30 0 56 49 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3179 ordered_query0056 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 0 30 47 49 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3752 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 30 0 47 17 1 19 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3782 ordered_query0047
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0760 (by decide +kernel) )) scalar057_05)

theorem coefficient_2077_0097 :
    rowColumnCheck integerGrams directData pair2077 97 = true :=
  row_decoded_column integerGrams directData pair2077 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair0097 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077
    pair0097 47 56 1 31 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2077.permutations pair_query0097.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2077 pair0097 2077 97 32 1 8 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2077 pair_query0097 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 31 56 25 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3150 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 31 1 56 57 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3180 ordered_query0123 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 1 31 47 57 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3753
    ordered_query2124 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 1 47 25 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3783 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_2077_0163 :
    rowColumnCheck integerGrams directData pair2077 163 = true :=
  row_decoded_column integerGrams directData pair2077 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair0163 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077
    pair0163 47 56 2 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2077.permutations pair_query0163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2077 pair0163 2077 163 32 1 8 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2077 pair_query0163 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 32 56 153 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3151 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 32 2 56 185 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3181 ordered_query0190 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 2 32 47 185 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3754
    ordered_query2191 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 2 47 153 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3784 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_2077_0228 :
    rowColumnCheck integerGrams directData pair2077 228 = true :=
  row_decoded_column integerGrams directData pair2077 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair0228 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077
    pair0228 47 56 3 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2077.permutations pair_query0228.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2077 pair0228 2077 228 32 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2077 pair_query0228 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 33 56 145 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3152 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 33 3 56 177 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3182 ordered_query0257 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 3 33 47 177 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3755
    ordered_query2258 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 3 47 145 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3785 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_2077_0292 :
    rowColumnCheck integerGrams directData pair2077 292 = true :=
  row_decoded_column integerGrams directData pair2077 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair0292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077
    pair0292 47 56 4 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2077.permutations pair_query0292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2077 pair0292 2077 292 32 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2077 pair_query0292 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 34 56 21 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3153 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 34 4 56 53 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3183 ordered_query0324 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 4 34 47 53 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3756
    ordered_query2325 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 4 47 21 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3786 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_2077_0535 :
    rowColumnCheck integerGrams directData pair2077 535 = true :=
  row_decoded_column integerGrams directData pair2077 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair0535 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077
    pair0535 47 56 8 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2077.permutations pair_query0535.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2077 pair0535 2077 535 32 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2077 pair_query0535 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 35 56 85 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3157 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 35 8 56 117 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3184 ordered_query0592 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 8 35 47 117 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3760
    ordered_query2392 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 8 47 85 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3787 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_2077_0762 :
    rowColumnCheck integerGrams directData pair2077 762 = true :=
  row_decoded_column integerGrams directData pair2077 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair0762 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077
    pair0762 47 56 12 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2077.permutations pair_query0762.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2077 pair0762 2077 762 32 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2077 pair_query0762 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 36 56 81 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3161 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 36 12 56 113 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3185 ordered_query0860 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 12 36 47 113 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3764
    ordered_query2459 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 12 47 81 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3788 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_2077_0959 :
    rowColumnCheck integerGrams directData pair2077 959 = true :=
  row_decoded_column integerGrams directData pair2077 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair0959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair0959 47 56 16 23 0 0 0 0 0 pair_query2077.permutations pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair0959 2077 959 32 1 8 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    16 23 56 19 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3165 ordered_query1597 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 23 16 56 51 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3172 ordered_query1128 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 16 23 47 51 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3768 ordered_query1588
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 23 16 47 19 2 19 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3775 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_1010 :
    rowColumnCheck integerGrams directData pair2077 1010 = true :=
  row_decoded_column integerGrams directData pair2077 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair1010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair1010 47 56 17 24 0 0 0 0 0 pair_query2077.permutations pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair1010 2077 1010 32 1 8 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 17 24 56 27 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3166 ordered_query1664 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 24 17 56 59 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3173 ordered_query1195 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 17 24 47 59 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3769 ordered_query1655 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 24 17 47 27 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3776 ordered_query1186 mixed_map027
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_1060 :
    rowColumnCheck integerGrams directData pair2077 1060 = true :=
  row_decoded_column integerGrams directData pair2077 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair1060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair1060 47 56 18 25 0 0 0 0 0 pair_query2077.permutations pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair1060 2077 1060 32 1 8 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 18 25 56 155 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3167 ordered_query1731 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 25 18 56 187 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3174 ordered_query1262 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 18 25 47 187 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3770 ordered_query1722 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 25 18 47 155 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3777 ordered_query1253 mixed_map155
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_1109 :
    rowColumnCheck integerGrams directData pair2077 1109 = true :=
  row_decoded_column integerGrams directData pair2077 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair1109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair1109 47 56 19 26 0 0 0 0 0 pair_query2077.permutations pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair1109 2077 1109 32 1 8 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 19 26 56 147 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3168 ordered_query1798 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 26 19 56 179 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3175 ordered_query1329 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 19 26 47 179 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3771 ordered_query1789 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 26 19 47 147 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3778 ordered_query1320 mixed_map147
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_1157 :
    rowColumnCheck integerGrams directData pair2077 1157 = true :=
  row_decoded_column integerGrams directData pair2077 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair1157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair1157 47 56 20 27 0 0 0 0 0 pair_query2077.permutations pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair1157 2077 1157 32 1 8 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 20 27 56 23 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3169 ordered_query1865 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 27 20 56 55 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3176 ordered_query1396 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 20 27 47 55 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3772 ordered_query1856 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 27 20 47 23 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3779 ordered_query1387 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_1204 :
    rowColumnCheck integerGrams directData pair2077 1204 = true :=
  row_decoded_column integerGrams directData pair2077 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair1204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair1204 47 56 21 28 0 0 0 0 0 pair_query2077.permutations pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair1204 2077 1204 32 1 8 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 21 28 56 87 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query1932 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 28 21 56 119 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3177 ordered_query1463 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 21 28 47 119 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3773 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 28 21 47 87 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3780 ordered_query1454 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_1250 :
    rowColumnCheck integerGrams directData pair2077 1250 = true :=
  row_decoded_column integerGrams directData pair2077 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair1250 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2077 pair1250 47 56 22 29 0 0 0 0 0 pair_query2077.permutations pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2077 pair1250 2077 1250 32 1 8 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2077 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 22 29 56 83 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query1999 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 29 22 56 115 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3178 ordered_query1530 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 22 29 47 115 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3774 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 29 22 47 83 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3781 ordered_query1521 mixed_map083
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2077_1822 :
    rowColumnCheck integerGrams directData pair2077 1822 = true :=
  row_decoded_column integerGrams directData pair2077 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2077 pair1822 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2077 pair1822 47 56 37 46 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2077.permutations
    pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData pair2077 pair1822 2077 1822 32 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2077
    pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 46 56 16 1 20 39 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3186 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0839 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 46 37 56 48 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3195 ordered_query2535
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 37 46 47 48 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3789 ordered_query3129 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 37 47 16 1 29 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3798 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1190 (by decide +kernel) )) scalar057_01)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
