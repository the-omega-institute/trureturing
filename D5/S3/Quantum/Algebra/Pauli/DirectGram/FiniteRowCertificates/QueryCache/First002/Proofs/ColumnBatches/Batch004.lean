/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch004.coefficient_0148_2129
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0148_2129 :
    rowColumnCheck integerGrams directData pair0148 2129 = true :=
  row_decoded_column integerGrams directData pair0148 pair2129 2129 pair_query2129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair2129 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair2129 2 17 50 54 0 0 0 0 0 pair_query0148.permutations pair_query2129.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair2129 148 2129 130 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query2129 holo_map130 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    50 54 17 25 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query3635 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 54 50 17 155 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query3367 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 50 54 2 155 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1189 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 54 50 2 25 2 5 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1193 ordered_query3352 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0148_2254 :
    rowColumnCheck integerGrams directData pair0148 2254 = true :=
  row_decoded_column integerGrams directData pair0148 pair2254 2254 pair_query2254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0148 pair2254 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0148 pair2254 2 17 60 64 0 0 0 0 0 pair_query0148.permutations pair_query2254.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0148 pair2254 148 2254 130 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0148 pair_query2254 holo_map130 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 64 17 24 2 8 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query4305 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 60 17 154 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query4037 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 60 64 2 154 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1199 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 64 60 2 24 2 5 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1203 ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_0016 :
    rowColumnCheck integerGrams directData pair0149 16 = true :=
  row_decoded_column integerGrams directData pair0149 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair0016 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0149 pair0016 2 18 0 16 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0149.permutations
    pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData pair0149 pair0016 149 16 2 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0149
    pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 16 18 136 1 10 4 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    16 0 18 138 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0150 ordered_query0018 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 0 16 2 138 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1206
    ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 0 2 136 1 14 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1222 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0560
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0149_0083 :
    rowColumnCheck integerGrams directData pair0149 83 = true :=
  row_decoded_column integerGrams directData pair0149 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair0083 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0149 pair0083 2 18 1 17 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0149.permutations
    pair_query0083.permutations (row_hnum_of_cached_queries integerGrams directData pair0149 pair0083 149 83 2 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0149
    pair_query0083 holo_map002 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 17 18 128 1 20 34 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0834 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 17 1 18 130 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0151 ordered_query0085 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 1 17 2 130 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1207 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 17 1 2 128 1 24 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1223 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0990 (by decide +kernel) )) scalar057_01)

theorem coefficient_0149_0149 :
    rowColumnCheck integerGrams directData pair0149 149 = true :=
  row_decoded_column integerGrams directData pair0149 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair0149 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0149 pair0149 2 18 2 18 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0149.permutations
    pair_query0149.permutations (row_hnum_of_cached_queries integerGrams directData pair0149 pair0149 149 149 2 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0149
    pair_query0149 holo_map002 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 18 18 0 0 2 18 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1224 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0152 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 18 2 18 2 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0152 ordered_query0152 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 2 18 2 2 1 12 12 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query1208 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 18 18 2 2 0 0 18 2 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1224 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1208 (by decide +kernel) )) scalar057_06)

theorem coefficient_0149_0214 :
    rowColumnCheck integerGrams directData pair0149 214 = true :=
  row_decoded_column integerGrams directData pair0149 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair0214 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0149 pair0214 2 18 3 19 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0149.permutations
    pair_query0214.permutations (row_hnum_of_cached_queries integerGrams directData pair0149 pair0214 149 214 2 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0149
    pair_query0214 holo_map002 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 19 18 8 1 20 34 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query1291 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0834 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 3 18 10 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0153 ordered_query0219 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 3 19 2 10 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1209
    ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 19 3 2 8 1 24 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1225 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0990
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0149_0278 :
    rowColumnCheck integerGrams directData pair0149 278 = true :=
  row_decoded_column integerGrams directData pair0149 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair0278 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149
    pair0278 2 18 4 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0149.permutations pair_query0278.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0149 pair0278 149 278 2 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0149 pair_query0278 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 20 18 140 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 20 4 18 142 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0154 ordered_query0286 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 4 20 2 142 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1210 ordered_query1342 mixed_map142
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 4 2 140 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1226 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0149_0521 :
    rowColumnCheck integerGrams directData pair0149 521 = true :=
  row_decoded_column integerGrams directData pair0149 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair0521 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149
    pair0521 2 18 8 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0149.permutations pair_query0521.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0149 pair0521 149 521 2 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0149 pair_query0521 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 21 18 204 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 21 8 18 206 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0155 ordered_query0554 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 8 21 2 206 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1214 ordered_query1409 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 8 2 204 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1227 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0149_0748 :
    rowColumnCheck integerGrams directData pair0149 748 = true :=
  row_decoded_column integerGrams directData pair0149 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair0748 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149
    pair0748 2 18 12 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0149.permutations pair_query0748.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0149 pair0748 149 748 2 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0149 pair_query0748 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 22 18 200 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 22 12 18 202 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0156 ordered_query0822 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 12 22 2 202 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1218 ordered_query1476 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 12 2 200 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0149_1295 :
    rowColumnCheck integerGrams directData pair0149 1295 = true :=
  row_decoded_column integerGrams directData pair0149 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair1295 2 18 23 30 0 0 0 0 0 pair_query0149.permutations pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair1295 149 1295 2 1 2 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23
    30 18 170 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0157 ordered_query2028 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 30 23 18 168 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0164 ordered_query1559 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 23 30 2 168 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1229 ordered_query2012
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 30 23 2 170 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1236 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_1339 :
    rowColumnCheck integerGrams directData pair0149 1339 = true :=
  row_decoded_column integerGrams directData pair0149 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair1339 2 18 24 31 0 0 0 0 0 pair_query0149.permutations pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair1339 149 1339 2 1 2 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24
    31 18 162 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query2095 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 31 24 18 160 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query1626 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 24 31 2 160 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1230 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 31 24 2 162 2 22 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1237 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_1382 :
    rowColumnCheck integerGrams directData pair0149 1382 = true :=
  row_decoded_column integerGrams directData pair0149 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair1382 2 18 25 32 0 0 0 0 0 pair_query0149.permutations pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair1382 149 1382 2 1 2 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    32 18 34 1 2 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query2162 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 25 18 32 1 2 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1693 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 25 32 2 32 1 32 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1231 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 32 25 2 34 1 22 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1238 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_1424 :
    rowColumnCheck integerGrams directData pair0149 1424 = true :=
  row_decoded_column integerGrams directData pair0149 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair1424 2 18 26 33 0 0 0 0 0 pair_query0149.permutations pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair1424 149 1424 2 1 2 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 26
    33 18 42 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query2229 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 26 18 40 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query1760 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 26 33 2 40 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1232 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 33 26 2 42 2 22 19 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1239 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_1465 :
    rowColumnCheck integerGrams directData pair0149 1465 = true :=
  row_decoded_column integerGrams directData pair0149 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair1465 2 18 27 34 0 0 0 0 0 pair_query0149.permutations pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair1465 149 1465 2 1 2 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 27
    34 18 174 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query2296 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 27 18 172 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query1827 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 27 34 2 172 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1233 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 34 27 2 174 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1240 ordered_query1811
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_1505 :
    rowColumnCheck integerGrams directData pair0149 1505 = true :=
  row_decoded_column integerGrams directData pair0149 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1505 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair1505 2 18 28 35 0 0 0 0 0 pair_query0149.permutations pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair1505 149 1505 2 1 2 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 28
    35 18 238 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query2363 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 28 18 236 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query1894 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 28 35 2 236 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1234 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 35 28 2 238 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1241 ordered_query1878
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_1544 :
    rowColumnCheck integerGrams directData pair0149 1544 = true :=
  row_decoded_column integerGrams directData pair0149 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair1544 2 18 29 36 0 0 0 0 0 pair_query0149.permutations pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair1544 149 1544 2 1 2 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 29
    36 18 234 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query2430 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 29 18 232 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query1961 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 29 36 2 232 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1235 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 36 29 2 234 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1242 ordered_query1945
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_1820 :
    rowColumnCheck integerGrams directData pair0149 1820 = true :=
  row_decoded_column integerGrams directData pair0149 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair1820 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149
    pair1820 2 18 37 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0149.permutations pair_query1820.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0149 pair1820 149 1820 2 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0149 pair_query1820 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 44 18 137 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0171 ordered_query2966 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 44 37 18 139 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0178 ordered_query2497 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 37 44 2 139 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1243 ordered_query2950 mixed_map139
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 44 37 2 137 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1250 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0149_2026 :
    rowColumnCheck integerGrams directData pair0149 2026 = true :=
  row_decoded_column integerGrams directData pair0149 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair2026 2 18 45 46 0 0 0 0 0 pair_query0149.permutations pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair2026 149 2026 2 1 2 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 45
    46 18 171 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query3100 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 46 45 18 169 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query3033 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 45 46 2 169 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1251 ordered_query3084
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 46 45 2 171 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1252 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_2075 :
    rowColumnCheck integerGrams directData pair0149 2075 = true :=
  row_decoded_column integerGrams directData pair0149 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2075 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149
    pair2075 2 18 47 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0149.permutations pair_query2075.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0149 pair2075 149 2075 2 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2075 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 54 18 153 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0181 ordered_query3636 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 54 47 18 155 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0188 ordered_query3167 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 18 47 54 2 155 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1253 ordered_query3620 mixed_map155
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 54 47 2 153 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1260 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0149_2201 :
    rowColumnCheck integerGrams directData pair0149 2201 = true :=
  row_decoded_column integerGrams directData pair0149 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair2201 2 18 55 56 0 0 0 0 0 pair_query0149.permutations pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair2201 149 2201 2 1 2 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 55
    56 18 187 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query3770 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 55 18 185 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query3703 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 55 56 2 185 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1261 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 56 55 2 187 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1262 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0149_2230 :
    rowColumnCheck integerGrams directData pair0149 2230 = true :=
  row_decoded_column integerGrams directData pair0149 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2230 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149
    pair2230 2 18 57 64 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0149.permutations pair_query2230.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0149 pair2230 149 2230 2 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2230 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 64 18 152 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0191 ordered_query4306 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 64
    57 18 154 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0198 ordered_query3837 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 57 64 2 154 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query1263 ordered_query4290 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 64
    57 2 152 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1270 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0149_2276 :
    rowColumnCheck integerGrams directData pair0149 2276 = true :=
  row_decoded_column integerGrams directData pair0149 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0149 pair2276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0149 pair2276 2 18 65 66 0 0 0 0 0 pair_query0149.permutations pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0149 pair2276 149 2276 2 1 2 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0149 pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 65
    66 18 186 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query4440 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 65 18 184 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query4373 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 65 66 2 184 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1271 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 66 65 2 186 3 5 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1272 ordered_query4357 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_0017 :
    rowColumnCheck integerGrams directData pair0150 17 = true :=
  row_decoded_column integerGrams directData pair0150 pair0017 17 pair_query0017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair0017 2 19 0 17 0 0 0 0 0 pair_query0150.permutations pair_query0017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair0017 150 17 10 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0017 holo_map010 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 17
    19 136 1 10 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query1158 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0424 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 17 0 19 130 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query0019 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 0 17 2 130 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1273 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 17 0 2 136 1 34 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1290 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_0082 :
    rowColumnCheck integerGrams directData pair0150 82 = true :=
  row_decoded_column integerGrams directData pair0150 pair0082 82 pair_query0082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0082 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair0082 2 19 1 16 0 0 0 0 0 pair_query0150.permutations pair_query0082.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair0082 150 82 10 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0082 holo_map010 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 16
    19 128 1 20 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query1091 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0804 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 16 1 19 138 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0150 ordered_query0086 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 1 16 2 138 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1274 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 16 1 2 128 1 14 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1289 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0590 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_0150 :
    rowColumnCheck integerGrams directData pair0150 150 = true :=
  row_decoded_column integerGrams directData pair0150 pair0150 150 pair_query0150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0150 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0150 pair0150 2 19 2 19 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0150.permutations
    pair_query0150.permutations (row_hnum_of_cached_queries integerGrams directData pair0150 pair0150 150 150 10 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0150
    pair_query0150 holo_map010 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 19 19 0 0 2 19 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1292 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0153 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 19 2 19 10 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0153 ordered_query0153 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 2 19 2 10 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1275 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    19 2 2 0 0 19 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1292 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1275 (by decide +kernel) )) scalar047_03)

theorem coefficient_0150_0213 :
    rowColumnCheck integerGrams directData pair0150 213 = true :=
  row_decoded_column integerGrams directData pair0150 pair0213 213 pair_query0213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0213 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0150 pair0213 2 19 3 18 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0150.permutations
    pair_query0213.permutations (row_hnum_of_cached_queries integerGrams directData pair0150 pair0213 150 213 10 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0150
    pair_query0213 holo_map010 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 18 19 8 1 20 24 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query1225 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0824 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 3 19 2 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0152 ordered_query0220 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 3 18 2 2 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query1276 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 19 18 3 2 8 1 34 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1291 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1390 (by decide +kernel) )) scalar030_02)

theorem coefficient_0150_0340 :
    rowColumnCheck integerGrams directData pair0150 340 = true :=
  row_decoded_column integerGrams directData pair0150 pair0340 340 pair_query0340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0340 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair0340 2 19 5 20 0 0 0 0 0 pair_query0150.permutations pair_query0340.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair0340 150 340 10 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0340 holo_map010 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 20
    19 132 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query1359 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 20 5 19 142 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query0354 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 5 20 2 142 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1278 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 20 5 2 132 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1293 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_0579 :
    rowColumnCheck integerGrams directData pair0150 579 = true :=
  row_decoded_column integerGrams directData pair0150 pair0579 579 pair_query0579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0579 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair0579 2 19 9 21 0 0 0 0 0 pair_query0150.permutations pair_query0579.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair0579 150 579 10 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0579 holo_map010 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 21
    19 196 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query1426 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 21 9 19 206 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query0622 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 9 21 2 206 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1282 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 21 9 2 196 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1294 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_0802 :
    rowColumnCheck integerGrams directData pair0150 802 = true :=
  row_decoded_column integerGrams directData pair0150 pair0802 802 pair_query0802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair0802 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair0802 2 19 13 22 0 0 0 0 0 pair_query0150.permutations pair_query0802.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair0802 150 802 10 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query0802 holo_map010 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13 22
    19 192 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query1493 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 22 13 19 202 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query0890 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 13 22 2 202 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1286 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 22 13 2 192 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1295 ordered_query0873 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_1296 :
    rowColumnCheck integerGrams directData pair0150 1296 = true :=
  row_decoded_column integerGrams directData pair0150 pair1296 1296 pair_query1296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1296 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150
    pair1296 2 19 23 31 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0150.permutations pair_query1296.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0150 pair1296 150 1296 10 2 8 10 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0150 pair_query1296 holo_map010
    holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 31 19 170 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query2096 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31 23 19 160 2 8 20 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0165 ordered_query1560 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 23 31 2 160 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1296
    ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 31 23 2 170 2 23 10
    28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1304 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0150_1338 :
    rowColumnCheck integerGrams directData pair0150 1338 = true :=
  row_decoded_column integerGrams directData pair0150 pair1338 1338 pair_query1338.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1338 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0150 pair1338 2 19 24 30 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0150.permutations
    pair_query1338.permutations (row_hnum_of_cached_queries integerGrams directData pair0150 pair1338 150 1338 10 2 8 11 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0150
    pair_query1338 holo_map010 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24 30 19 162 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0158 ordered_query2029 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 30 24 19 168 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0164 ordered_query1627
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 24 30 2 168 2 27 10 28 1 1
    (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1297 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 30 24 2 162 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
    ordered_query1303 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0150_1383 :
    rowColumnCheck integerGrams directData pair0150 1383 = true :=
  row_decoded_column integerGrams directData pair0150 pair1383 1383 pair_query1383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1383 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair1383 2 19 25 33 0 0 0 0 0 pair_query0150.permutations pair_query1383.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair1383 150 1383 10 2 8 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query1383 holo_map010 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    33 19 34 1 2 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query2230 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 33 25 19 40 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query1694 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 25 33 2 40 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1298 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 33 25 2 34 1 23 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query1306 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_1423 :
    rowColumnCheck integerGrams directData pair0150 1423 = true :=
  row_decoded_column integerGrams directData pair0150 pair1423 1423 pair_query1423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1423 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair1423 2 19 26 32 0 0 0 0 0 pair_query0150.permutations pair_query1423.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair1423 150 1423 10 2 8 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query1423 holo_map010 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 26
    32 19 42 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query2163 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 26 19 32 1 2 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1761 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 26 32 2 32 1 33 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1299 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 32 26 2 42 2 23 19 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1305 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_1849 :
    rowColumnCheck integerGrams directData pair0150 1849 = true :=
  row_decoded_column integerGrams directData pair0150 pair1849 1849 pair_query1849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair1849 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair1849 2 19 38 44 0 0 0 0 0 pair_query0150.permutations pair_query1849.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair1849 150 1849 10 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query1849 holo_map010 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38
    44 19 129 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query2967 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 44 38 19 139 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query2565 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 38 44 2 139 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1311 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 44 38 2 129 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1317 ordered_query2548 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_2094 :
    rowColumnCheck integerGrams directData pair0150 2094 = true :=
  row_decoded_column integerGrams directData pair0150 pair2094 2094 pair_query2094.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair2094 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair2094 2 19 48 54 0 0 0 0 0 pair_query0150.permutations pair_query2094.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair2094 150 2094 10 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query2094 holo_map010 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48
    54 19 145 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query3637 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 54 48 19 155 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query3235 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 48 54 2 155 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1321 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 54 48 2 145 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1327 ordered_query3218 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0150_2239 :
    rowColumnCheck integerGrams directData pair0150 2239 = true :=
  row_decoded_column integerGrams directData pair0150 pair2239 2239 pair_query2239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0150 pair2239 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0150 pair2239 2 19 58 64 0 0 0 0 0 pair_query0150.permutations pair_query2239.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0150 pair2239 150 2239 10 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0150 pair_query2239 holo_map010 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58
    64 19 144 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query4307 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 58 19 154 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query3905 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 58 64 2 154 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1331 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 64 58 2 144 2 5 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1337 ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0151_0151 :
    rowColumnCheck integerGrams directData pair0151 151 = true :=
  row_decoded_column integerGrams directData pair0151 pair0151 151 pair_query0151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair0151 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0151 pair0151 2 20 2 20 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0151.permutations
    pair_query0151.permutations (row_hnum_of_cached_queries integerGrams directData pair0151 pair0151 151 151 142 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0151
    pair_query0151 holo_map142 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 20 20 0 0 2 20 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0154 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 20 2 20 142 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0154 ordered_query0154 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 2 20 2 142 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1342 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    20 2 2 0 0 20 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1360 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1342 (by decide +kernel) )) scalar030_06)

theorem coefficient_0151_0276 :
    rowColumnCheck integerGrams directData pair0151 276 = true :=
  row_decoded_column integerGrams directData pair0151 pair0276 276 pair_query0276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair0276 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0151
    pair0276 2 20 4 18 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0151.permutations pair_query0276.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0151 pair0276 151 276 142 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0151 pair_query0276 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 18 20 140 2 1 2 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 4 20 2 1 2 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0152 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 18 2 2 1 14 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1344
    ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 4 2 140 2 11 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1358 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0151_0339 :
    rowColumnCheck integerGrams directData pair0151 339 = true :=
  row_decoded_column integerGrams directData pair0151 pair0339 339 pair_query0339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair0339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0151 pair0339 2 20 5 19 0 0 0 0 0 pair_query0151.permutations pair_query0339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0151 pair0339 151 339 142 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0151 pair_query0339 holo_map142 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5
    19 20 132 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 19 5 20 10 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 19 2 10 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1345 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 5 2 132 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1359 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) )) scalar065_10)

theorem coefficient_0151_0397 :
    rowColumnCheck integerGrams directData pair0151 397 = true :=
  row_decoded_column integerGrams directData pair0151 pair0397 397 pair_query0397.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair0397 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0151
    pair0397 2 20 6 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0151.permutations pair_query0397.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0151 pair0397 151 397 142 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0151 pair_query0397 holo_map142
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 16 20 4 1 2 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0140
    ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 6 20 138 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0150 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 20 6 16 2 138 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1346 ordered_query1074 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 6 2 4 1 14 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1356 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) )) scalar030_03)

theorem coefficient_0151_0458 :
    rowColumnCheck integerGrams directData pair0151 458 = true :=
  row_decoded_column integerGrams directData pair0151 pair0458 458 pair_query0458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair0458 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0151 pair0458 2 20 7 17 0 0 0 0 0 pair_query0151.permutations pair_query0458.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0151 pair0458 151 458 142 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0151 pair_query0458 holo_map142 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    17 20 12 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 17 7 20 130 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 17 2 130 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1347 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 7 2 12 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1357 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) )) scalar065_10)

theorem coefficient_0151_0637 :
    rowColumnCheck integerGrams directData pair0151 637 = true :=
  row_decoded_column integerGrams directData pair0151 pair0637 637 pair_query0637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair0637 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0151 pair0637 2 20 10 22 0 0 0 0 0 pair_query0151.permutations pair_query0637.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0151 pair0637 151 637 142 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0151 pair_query0637 holo_map142 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 22
    20 68 1 2 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 22 10 20 202 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query0690 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 10 22 2 202 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1350 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 10 2 68 1 24 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0151_0854 :
    rowColumnCheck integerGrams directData pair0151 854 = true :=
  row_decoded_column integerGrams directData pair0151 pair0854 854 pair_query0854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair0854 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0151 pair0854 2 20 14 21 0 0 0 0 0 pair_query0151.permutations pair_query0854.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0151 pair0854 151 854 142 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0151 pair_query0854 holo_map142 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 21
    20 64 1 2 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 21 14 20 206 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query0958 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 14 21 2 206 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1354 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 14 2 64 1 34 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0151_1384 :
    rowColumnCheck integerGrams directData pair0151 1384 = true :=
  row_decoded_column integerGrams directData pair0151 pair1384 1384 pair_query1384.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair1384 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0151 pair1384 2 20 25 34 0 0 0 0 0 pair_query0151.permutations pair_query1384.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0151 pair1384 151 1384 142 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0151 pair_query1384 holo_map142 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    34 20 34 1 2 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 34 25 20 172 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0168 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 25 34 2 172 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1365 ordered_query2280 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34 25 2 34 1 24 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0151_1463 :
    rowColumnCheck integerGrams directData pair0151 1463 = true :=
  row_decoded_column integerGrams directData pair0151 pair1463 1463 pair_query1463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0151 pair1463 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0151 pair1463 2 20 27 32 0 0 0 0 0 pair_query0151.permutations pair_query1463.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0151 pair1463 151 1463 142 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0151 pair_query1463 holo_map142 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 27
    32 20 174 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0161 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 27 20 32 1 2 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27 32 2 32 1 34 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 32 27 2 174 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1372 ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0152_0152 :
    rowColumnCheck integerGrams directData pair0152 152 = true :=
  row_decoded_column integerGrams directData pair0152 pair0152 152 pair_query0152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0152 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0152 pair0152 2 21 2 21 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0152.permutations
    pair_query0152.permutations (row_hnum_of_cached_queries integerGrams directData pair0152 pair0152 152 152 206 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0152
    pair_query0152 holo_map206 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 21 21 0 0 2 21 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0155 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 21 2 21 206 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0155 ordered_query0155 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 2 21 2 206 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1409 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    21 2 2 0 0 21 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1428 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1409 (by decide +kernel) )) scalar030_06)

theorem coefficient_0152_0403 :
    rowColumnCheck integerGrams directData pair0152 403 = true :=
  row_decoded_column integerGrams directData pair0152 pair0403 403 pair_query0403.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0403 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0152 pair0403 2 21 6 22 0 0 0 0 0 pair_query0152.permutations pair_query0403.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0152 pair0403 152 403 206 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0403 holo_map206 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    22 21 4 1 2 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 22 6 21 202 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0156 ordered_query0423 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 6 22 2 202 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1413 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 6 2 4 1 24 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0152_0518 :
    rowColumnCheck integerGrams directData pair0152 518 = true :=
  row_decoded_column integerGrams directData pair0152 pair0518 518 pair_query0518.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0518 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0152
    pair0518 2 21 8 18 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0152.permutations pair_query0518.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0152 pair0518 152 518 206 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0518 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 18 21 204 2 1 2 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 8 21 2 1 2 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0152 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 8 18 2 2 1 15 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1415
    ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 8 2 204 2 11 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1425 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0152_0577 :
    rowColumnCheck integerGrams directData pair0152 577 = true :=
  row_decoded_column integerGrams directData pair0152 pair0577 577 pair_query0577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0152 pair0577 2 21 9 19 0 0 0 0 0 pair_query0152.permutations pair_query0577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0152 pair0577 152 577 206 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0577 holo_map206 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9
    19 21 196 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 19 9 21 10 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 19 2 10 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1416 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 9 2 196 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1426 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) )) scalar065_10)

theorem coefficient_0152_0631 :
    rowColumnCheck integerGrams directData pair0152 631 = true :=
  row_decoded_column integerGrams directData pair0152 pair0631 631 pair_query0631.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0631 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0152
    pair0631 2 21 10 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0152.permutations pair_query0631.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0152 pair0631 152 631 206 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0631 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 16 21 68 1 2 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0144 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 10 21 138 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0150 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 10 16 2 138 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1417 ordered_query1074 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 10 2 68 1 14 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1423 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) )) scalar030_03)

theorem coefficient_0152_0688 :
    rowColumnCheck integerGrams directData pair0152 688 = true :=
  row_decoded_column integerGrams directData pair0152 pair0688 688 pair_query0688.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0688 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0152 pair0688 2 21 11 17 0 0 0 0 0 pair_query0152.permutations pair_query0688.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0152 pair0688 152 688 206 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0688 holo_map206 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11
    17 21 76 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 17 11 21 130 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 17 2 130 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1418 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 11 2 76 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1424 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) )) scalar065_10)

theorem coefficient_0152_0853 :
    rowColumnCheck integerGrams directData pair0152 853 = true :=
  row_decoded_column integerGrams directData pair0152 pair0853 853 pair_query0853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0853 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0152 pair0853 2 21 14 20 0 0 0 0 0 pair_query0152.permutations pair_query0853.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0152 pair0853 152 853 206 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0853 holo_map206 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14
    20 21 64 1 2 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 20 14 21 142 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query0959 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 14 20 2 142 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1421 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 14 2 64 1 24 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0152_1385 :
    rowColumnCheck integerGrams directData pair0152 1385 = true :=
  row_decoded_column integerGrams directData pair0152 pair1385 1385 pair_query1385.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair1385 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0152 pair1385 2 21 25 35 0 0 0 0 0 pair_query0152.permutations pair_query1385.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0152 pair1385 152 1385 206 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0152 pair_query1385 holo_map206 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    35 21 34 1 2 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 35 25 21 236 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0169 ordered_query1696 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 25 35 2 236 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1432 ordered_query2347 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35 25 2 34 1 25 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0152_1502 :
    rowColumnCheck integerGrams directData pair0152 1502 = true :=
  row_decoded_column integerGrams directData pair0152 pair1502 1502 pair_query1502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair1502 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0152 pair1502 2 21 28 32 0 0 0 0 0 pair_query0152.permutations pair_query1502.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0152 pair1502 152 1502 206 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0152 pair_query1502 holo_map206 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 28
    32 21 238 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0162 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 28 21 32 1 2 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28 32 2 32 1 35 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 32 28 2 238 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1439 ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0153_0153 :
    rowColumnCheck integerGrams directData pair0153 153 = true :=
  row_decoded_column integerGrams directData pair0153 pair0153 153 pair_query0153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0153 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0153 pair0153 2 22 2 22 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0153.permutations
    pair_query0153.permutations (row_hnum_of_cached_queries integerGrams directData pair0153 pair0153 153 153 202 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0153
    pair_query0153 holo_map202 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 22 22 0 0 2 22 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0156 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 22 2 22 202 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0156 ordered_query0156 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 2 22 2 202 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1476 ordered_query1476 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    22 2 2 0 0 22 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1496 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1476 (by decide +kernel) )) scalar030_06)

theorem coefficient_0153_0402 :
    rowColumnCheck integerGrams directData pair0153 402 = true :=
  row_decoded_column integerGrams directData pair0153 pair0402 402 pair_query0402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0402 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0153 pair0402 2 22 6 21 0 0 0 0 0 pair_query0153.permutations pair_query0402.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0153 pair0402 153 402 202 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0402 holo_map202 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    21 22 4 1 2 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 21 6 22 206 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0155 ordered_query0424 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 6 21 2 206 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1480 ordered_query1409 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 6 2 4 1 34 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0153_0635 :
    rowColumnCheck integerGrams directData pair0153 635 = true :=
  row_decoded_column integerGrams directData pair0153 pair0635 635 pair_query0635.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0635 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0153 pair0635 2 22 10 20 0 0 0 0 0 pair_query0153.permutations pair_query0635.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0153 pair0635 153 635 202 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0635 holo_map202 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10
    20 22 68 1 2 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 20 10 22 142 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0154 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 20 2 142 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1484 ordered_query1342 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 10 2 68 1 34 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) )) scalar065_10)

theorem coefficient_0153_0744 :
    rowColumnCheck integerGrams directData pair0153 744 = true :=
  row_decoded_column integerGrams directData pair0153 pair0744 744 pair_query0744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0744 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0153
    pair0744 2 22 12 18 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0153.permutations pair_query0744.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0153 pair0744 153 744 202 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0744 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 18 22 200 2 1 2 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 12 22 2 1 2 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0152 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 12 18 2 2 1 16 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1486
    ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 12 2 200 2 11 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1492 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0153_0799 :
    rowColumnCheck integerGrams directData pair0153 799 = true :=
  row_decoded_column integerGrams directData pair0153 pair0799 799 pair_query0799.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0799 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0153 pair0799 2 22 13 19 0 0 0 0 0 pair_query0153.permutations pair_query0799.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0153 pair0799 153 799 202 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0799 holo_map202 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13
    19 22 192 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 19 13 22 10 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 19 2 10 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1487 ordered_query1275 mixed_map010 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 13 2 192 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1493 ordered_query0873
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) )) scalar065_10)

theorem coefficient_0153_0849 :
    rowColumnCheck integerGrams directData pair0153 849 = true :=
  row_decoded_column integerGrams directData pair0153 pair0849 849 pair_query0849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0849 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0153
    pair0849 2 22 14 16 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0153.permutations pair_query0849.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0153 pair0849 153 849 202 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0849 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 16 22 64 1 2 4 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0148 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 14 22 138 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0150 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 22 14 16 2 138 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1488 ordered_query1074 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 14 2 64 1 14 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1490 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) )) scalar030_03)

theorem coefficient_0153_0902 :
    rowColumnCheck integerGrams directData pair0153 902 = true :=
  row_decoded_column integerGrams directData pair0153 pair0902 902 pair_query0902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0902 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0153 pair0902 2 22 15 17 0 0 0 0 0 pair_query0153.permutations pair_query0902.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0153 pair0902 153 902 202 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0902 holo_map202 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 15
    17 22 72 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 17 15 22 130 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 17 2 130 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1489 ordered_query1141 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 15 2 72 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1491 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) )) scalar065_10)

theorem coefficient_0153_1386 :
    rowColumnCheck integerGrams directData pair0153 1386 = true :=
  row_decoded_column integerGrams directData pair0153 pair1386 1386 pair_query1386.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair1386 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0153 pair1386 2 22 25 36 0 0 0 0 0 pair_query0153.permutations pair_query1386.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0153 pair1386 153 1386 202 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0153 pair_query1386 holo_map202 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    36 22 34 1 2 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 36 25 22 232 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0170 ordered_query1697 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 25 36 2 232 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1499 ordered_query2414 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36 25 2 34 1 26 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0153_1540 :
    rowColumnCheck integerGrams directData pair0153 1540 = true :=
  row_decoded_column integerGrams directData pair0153 pair1540 1540 pair_query1540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair1540 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0153 pair1540 2 22 29 32 0 0 0 0 0 pair_query0153.permutations pair_query1540.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0153 pair1540 153 1540 202 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0153 pair_query1540 holo_map202 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 29
    32 22 234 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0163 ordered_query2166 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 29 22 32 1 2 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29 32 2 32 1 36 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 32 29 2 234 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1506 ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0154_0025 :
    rowColumnCheck integerGrams directData pair0154 25 = true :=
  row_decoded_column integerGrams directData pair0154 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0025 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0154 pair0025 2 23 0 25 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0154.permutations
    pair_query0025.permutations (row_hnum_of_cached_queries integerGrams directData pair0154 pair0025 154 25 170 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0154
    pair_query0025 holo_map170 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 25 23 136 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    25 0 23 34 1 2 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0159 ordered_query0023 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 0 25 2 34 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query1541 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 23 25 0 2 136 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query1566 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) )) scalar030_05)

theorem coefficient_0154_0092 :
    rowColumnCheck integerGrams directData pair0154 92 = true :=
  row_decoded_column integerGrams directData pair0154 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0154 pair0092 2 23 1 26 0 0 0 0 0 pair_query0154.permutations pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0154 pair0092 154 92 170 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    26 23 128 1 20 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 26 1 23 42 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query0090 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 1 26 2 42 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1542 ordered_query1744 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 1 2 128 1 5 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )) scalar065_10)

theorem coefficient_0154_0154 :
    rowColumnCheck integerGrams directData pair0154 154 = true :=
  row_decoded_column integerGrams directData pair0154 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0154 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0154
    pair0154 2 23 2 23 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0154.permutations pair_query0154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0154 pair0154 154 154 170 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0154 holo_map170 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 23 23 0 0 2 23 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 2 23 170 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0157 ordered_query0157 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 2 23 2 170 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query1543 ordered_query1543
    mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 23 2 2 0 0 23 2 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query1564 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1543 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0154_0219 :
    rowColumnCheck integerGrams directData pair0154 219 = true :=
  row_decoded_column integerGrams directData pair0154 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0154 pair0219 2 23 3 24 0 0 0 0 0 pair_query0154.permutations pair_query0219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0154 pair0219 154 219 170 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0219 holo_map170 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    24 23 8 1 20 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 24 3 23 162 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query0224 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 3 24 2 162 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1544 ordered_query1610 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 3 2 8 1 5 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )) scalar065_10)

theorem coefficient_0154_0408 :
    rowColumnCheck integerGrams directData pair0154 408 = true :=
  row_decoded_column integerGrams directData pair0154 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0408 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0154 pair0408 2 23 6 27 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0154.permutations
    pair_query0408.permutations (row_hnum_of_cached_queries integerGrams directData pair0154 pair0408 154 408 170 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0154
    pair_query0408 holo_map170 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 27 23 4 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0140 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    27 6 23 174 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0161 ordered_query0425 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 6 27 2 174 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1547
    ordered_query1811 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 6 2 4 1 5 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0212
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0154_0643 :
    rowColumnCheck integerGrams directData pair0154 643 = true :=
  row_decoded_column integerGrams directData pair0154 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0643 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0154 pair0643 2 23 10 28 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0154.permutations
    pair_query0643.permutations (row_hnum_of_cached_queries integerGrams directData pair0154 pair0643 154 643 170 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0154
    pair_query0643 holo_map170 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 28 23 68 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0144 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    28 10 23 238 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0162 ordered_query0693 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 10 28 2 238 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1551
    ordered_query1878 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 10 2 68 1 5 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1569 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0212
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0154_0862 :
    rowColumnCheck integerGrams directData pair0154 862 = true :=
  row_decoded_column integerGrams directData pair0154 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0862 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0154 pair0862 2 23 14 29 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0154.permutations
    pair_query0862.permutations (row_hnum_of_cached_queries integerGrams directData pair0154 pair0862 154 862 170 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0154
    pair_query0862 holo_map170 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 29 23 64 1 2 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0148 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    29 14 23 234 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0163 ordered_query0961 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 14 29 2 234 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1555
    ordered_query1945 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 14 2 64 1 5 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0212
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0154_0968 :
    rowColumnCheck integerGrams directData pair0154 968 = true :=
  row_decoded_column integerGrams directData pair0154 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0154 pair0968 2 23 16 32 0 0 0 0 0 pair_query0154.permutations pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0154 pair0968 154 968 170 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    16 32 23 138 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0150 ordered_query2167 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 32 16 23 32 1 2 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query1095 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 16 32 2 32 1 20 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1557 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 32 16 2 138 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1573 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
