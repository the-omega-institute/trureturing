/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch009.coefficient_0243_0049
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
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

theorem coefficient_0243_0049 :
    rowColumnCheck integerGrams directData pair0243 49 = true :=
  row_decoded_column integerGrams directData pair0243 pair0049 49 pair_query0049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair0049 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair0049 3 48 0 49 0 0 0 0 0 pair_query0243.permutations pair_query0049.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair0049 243 49 153 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query0049 holo_map153 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0
    49 48 128 1 10 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0428 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 0 48 25 2 9 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 49 3 25 2 17 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3216 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 49 0 3 128 1 38 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3265 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1520 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_0116 :
    rowColumnCheck integerGrams directData pair0243 116 = true :=
  row_decoded_column integerGrams directData pair0243 pair0116 116 pair_query0116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair0116 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0243 pair0116 3 48 1 50 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0243.permutations
    pair_query0116.permutations (row_hnum_of_cached_queries integerGrams directData pair0243 pair0116 243 116 153 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0243 pair_query0116 holo_map153 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 50 48 136 1 30 38 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0202 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 1 48 17 1 3 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0251 ordered_query0115 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 50 3 17 1 11 13 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3217 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0453 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 50 1 3 136 1 28 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3266 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1140 (by decide +kernel) )) scalar030_02)

theorem coefficient_0243_0178 :
    rowColumnCheck integerGrams directData pair0243 178 = true :=
  row_decoded_column integerGrams directData pair0243 pair0178 178 pair_query0178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair0178 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair0178 3 48 2 47 0 0 0 0 0 pair_query0243.permutations pair_query0178.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair0178 243 178 153 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query0178 holo_map153 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    47 48 8 1 30 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1208 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 47 2 48 145 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0248 ordered_query0182 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2 47 3 145 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3218 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 2 3 8 1 18 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3263 ordered_query0137 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0740 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_0243 :
    rowColumnCheck integerGrams directData pair0243 243 = true :=
  row_decoded_column integerGrams directData pair0243 pair0243 243 pair_query0243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair0243 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0243 pair0243 3 48 3 48 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0243.permutations
    pair_query0243.permutations (row_hnum_of_cached_queries integerGrams directData pair0243 pair0243 243 243 153 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0243
    pair_query0243 holo_map153 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 48 48 0 0 3 48 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0249 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 48 3 48 153 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0249 ordered_query0249 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3 48 3 153 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3219 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    48 3 3 0 0 48 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3264 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3219 (by decide +kernel) )) scalar047_03)

theorem coefficient_0243_0432 :
    rowColumnCheck integerGrams directData pair0243 432 = true :=
  row_decoded_column integerGrams directData pair0243 pair0432 432 pair_query0432.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair0432 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair0432 3 48 6 51 0 0 0 0 0 pair_query0243.permutations pair_query0432.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair0432 243 432 153 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query0432 holo_map153 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    51 48 12 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 51 6 48 149 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query0450 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0003
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 6 51 3 149 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3222 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 6 3 12 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_0667 :
    rowColumnCheck integerGrams directData pair0243 667 = true :=
  row_decoded_column integerGrams directData pair0243 pair0667 667 pair_query0667.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair0667 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair0667 3 48 10 52 0 0 0 0 0 pair_query0243.permutations pair_query0667.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair0667 243 667 153 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query0667 holo_map153 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    10 52 48 76 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 52 10 48 213 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query0718 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 10 52 3 213 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3226 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 10 3 76 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_0886 :
    rowColumnCheck integerGrams directData pair0243 886 = true :=
  row_decoded_column integerGrams directData pair0243 pair0886 886 pair_query0886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair0886 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair0886 3 48 14 53 0 0 0 0 0 pair_query0243.permutations pair_query0886.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair0886 243 886 153 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query0886 holo_map153 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    14 53 48 72 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 53 14 48 209 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 14 53 3 209 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3230 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 14 3 72 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_1089 :
    rowColumnCheck integerGrams directData pair0243 1089 = true :=
  row_decoded_column integerGrams directData pair0243 pair1089 1089 pair_query1089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair1089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair1089 3 48 18 54 0 0 0 0 0 pair_query0243.permutations pair_query1089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair1089 243 1089 153 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query1089 holo_map153 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 54 48 10 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query3666 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 54 18 48 147 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query1254 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 18 54 3 147 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3234 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 54 18 3 10 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3270 ordered_query1209 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_1405 :
    rowColumnCheck integerGrams directData pair0243 1405 = true :=
  row_decoded_column integerGrams directData pair0243 pair1405 1405 pair_query1405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair1405 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair1405 3 48 25 55 0 0 0 0 0 pair_query0243.permutations pair_query1405.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair1405 243 1405 153 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query1405 holo_map153 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 55 48 42 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query3733 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 25 48 179 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query1723 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 25 55 3 179 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3241 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 55 25 3 42 2 6 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3271 ordered_query1678 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_1672 :
    rowColumnCheck integerGrams directData pair0243 1672 = true :=
  row_decoded_column integerGrams directData pair0243 pair1672 1672 pair_query1672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair1672 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair1672 3 48 32 56 0 0 0 0 0 pair_query0243.permutations pair_query1672.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair1672 243 1672 153 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query1672 holo_map153 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    32 56 48 40 2 9 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query3800 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 32 48 177 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query2192 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 32 56 3 177 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3248 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 56 32 3 40 2 6 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3272 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_1835 :
    rowColumnCheck integerGrams directData pair0243 1835 = true :=
  row_decoded_column integerGrams directData pair0243 pair1835 1835 pair_query1835.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair1835 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0243 pair1835 3 48 37 59 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0243.permutations
    pair_query1835.permutations (row_hnum_of_cached_queries integerGrams directData pair0243 pair1835 243 1835 153 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0243
    pair_query1835 holo_map153 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 59 48 129 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0238 ordered_query4001 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    59 37 48 24 2 9 24 28 1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0260 ordered_query2527 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 37 59 3 24 2 21 18 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3253 ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 59 37 3 129 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3275 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0243_1865 :
    rowColumnCheck integerGrams directData pair0243 1865 = true :=
  row_decoded_column integerGrams directData pair0243 pair1865 1865 pair_query1865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair1865 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair1865 3 48 38 60 0 0 0 0 0 pair_query0243.permutations pair_query1865.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair1865 243 1865 153 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query1865 holo_map153 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    38 60 48 137 2 9 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query4068 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 38 48 16 1 3 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query2594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 60 3 16 1 21 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3254 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 60 38 3 137 2 22 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3276 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0243_1890 :
    rowColumnCheck integerGrams directData pair0243 1890 = true :=
  row_decoded_column integerGrams directData pair0243 pair1890 1890 pair_query1890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair1890 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243
    pair1890 3 48 39 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0243.permutations pair_query1890.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0243 pair1890 243 1890 153 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0243 pair_query1890
    holo_map153 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 39 57 48 9 2 9 24 28 1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0240 ordered_query3867 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 39 48 144 2 1 26 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0258 ordered_query2661 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 39 57 3 144 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3255
    ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 57 39 3 9 2 21 18 28
    1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3273 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0243_1918 :
    rowColumnCheck integerGrams directData pair0243 1918 = true :=
  row_decoded_column integerGrams directData pair0243 pair1918 1918 pair_query1918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0243 pair1918 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0243 pair1918 3 48 40 58 0 0 0 0 0 pair_query0243.permutations pair_query1918.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0243 pair1918 243 1918 153 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0243 pair_query1918 holo_map153 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 58 48 1 1 3 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0151 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 58 40 48 152 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query2728 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 40 58 3 152 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3256 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 40 3 1 1 21 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3274 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0853 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_0048 :
    rowColumnCheck integerGrams directData pair0244 48 = true :=
  row_decoded_column integerGrams directData pair0244 pair0048 48 pair_query0048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair0048 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair0048 3 49 0 48 0 0 0 0 0 pair_query0244.permutations pair_query0048.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair0048 244 48 25 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query0048 holo_map025 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 48
    49 128 1 10 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0438 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 48 0 49 153 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 48 3 153 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3283 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 0 3 128 1 28 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3331 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_0113 :
    rowColumnCheck integerGrams directData pair0244 113 = true :=
  row_decoded_column integerGrams directData pair0244 pair0113 113 pair_query0113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair0113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair0113 3 49 1 47 0 0 0 0 0 pair_query0244.permutations pair_query0113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair0113 244 113 25 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query0113 holo_map025 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 47
    49 136 1 30 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1208 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 47 1 49 145 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0248 ordered_query0116 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 1 47 3 145 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 1 3 136 1 18 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3330 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0740 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_0181 :
    rowColumnCheck integerGrams directData pair0244 181 = true :=
  row_decoded_column integerGrams directData pair0244 pair0181 181 pair_query0181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair0181 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0244 pair0181 3 49 2 50 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0244.permutations
    pair_query0181.permutations (row_hnum_of_cached_queries integerGrams directData pair0244 pair0181 244 181 25 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0244
    pair_query0181 holo_map025 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 50 49 8 1 30 38 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    50 2 49 17 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0251 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 50 3 17 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query3285 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 50 2 3 8 1 28 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3333 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1140 (by decide +kernel) )) scalar030_02)

theorem coefficient_0244_0244 :
    rowColumnCheck integerGrams directData pair0244 244 = true :=
  row_decoded_column integerGrams directData pair0244 pair0244 244 pair_query0244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair0244 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0244 pair0244 3 49 3 49 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0244.permutations
    pair_query0244.permutations (row_hnum_of_cached_queries integerGrams directData pair0244 pair0244 244 244 25 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0244
    pair_query0244 holo_map025 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 49 49 0 0 3 49 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0250 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 49 3 49 25 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0250 ordered_query0250 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 3 49 3 25 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3286 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    49 3 3 0 0 49 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3332 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3286 (by decide +kernel) )) scalar047_03)

theorem coefficient_0244_0371 :
    rowColumnCheck integerGrams directData pair0244 371 = true :=
  row_decoded_column integerGrams directData pair0244 pair0371 371 pair_query0371.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair0371 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair0371 3 49 5 51 0 0 0 0 0 pair_query0244.permutations pair_query0371.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair0371 244 371 25 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query0371 holo_map025 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 51
    49 140 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 51 5 49 149 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query0384 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 5 51 3 149 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3288 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 5 3 140 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_0610 :
    rowColumnCheck integerGrams directData pair0244 610 = true :=
  row_decoded_column integerGrams directData pair0244 pair0610 610 pair_query0610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair0610 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair0610 3 49 9 52 0 0 0 0 0 pair_query0244.permutations pair_query0610.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair0610 244 610 25 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query0610 holo_map025 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 52
    49 204 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 52 9 49 213 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query0652 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 9 52 3 213 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3292 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 9 3 204 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_0833 :
    rowColumnCheck integerGrams directData pair0244 833 = true :=
  row_decoded_column integerGrams directData pair0244 pair0833 833 pair_query0833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair0833 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair0833 3 49 13 53 0 0 0 0 0 pair_query0244.permutations pair_query0833.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair0833 244 833 25 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query0833 holo_map025 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13 53
    49 200 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 53 13 49 209 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 53 3 209 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3296 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 13 3 200 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0874 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_1040 :
    rowColumnCheck integerGrams directData pair0244 1040 = true :=
  row_decoded_column integerGrams directData pair0244 pair1040 1040 pair_query1040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1040 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair1040 3 49 17 54 0 0 0 0 0 pair_query0244.permutations pair_query1040.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair1040 244 1040 25 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1040 holo_map025 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17
    54 49 138 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query3667 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 54 17 49 147 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query1188 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 17 54 3 147 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3300 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 54 17 3 138 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3337 ordered_query1142 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_1363 :
    rowColumnCheck integerGrams directData pair0244 1363 = true :=
  row_decoded_column integerGrams directData pair0244 pair1363 1363 pair_query1363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1363 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair1363 3 49 24 55 0 0 0 0 0 pair_query0244.permutations pair_query1363.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair1363 244 1363 25 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1363 holo_map025 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24
    55 49 170 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query3734 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 24 49 179 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query1657 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 24 55 3 179 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3307 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 55 24 3 170 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3338 ordered_query1611 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_1637 :
    rowColumnCheck integerGrams directData pair0244 1637 = true :=
  row_decoded_column integerGrams directData pair0244 pair1637 1637 pair_query1637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1637 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair1637 3 49 31 56 0 0 0 0 0 pair_query0244.permutations pair_query1637.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair1637 244 1637 25 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1637 holo_map025 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31
    56 49 168 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query3801 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 31 49 177 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query2126 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 31 56 3 177 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3314 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 56 31 3 168 2 6 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3339 ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_1834 :
    rowColumnCheck integerGrams directData pair0244 1834 = true :=
  row_decoded_column integerGrams directData pair0244 pair1834 1834 pair_query1834.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1834 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244
    pair1834 3 49 37 58 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0244.permutations pair_query1834.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0244 pair1834 244 1834 25 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1834 holo_map025
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 58 49 129 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0238 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58 37 49 152 2 9 24 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0259 ordered_query2528 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 37 58 3 152 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3320
    ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 37 3 129 2 22 10
    28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3341 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0244_1862 :
    rowColumnCheck integerGrams directData pair0244 1862 = true :=
  row_decoded_column integerGrams directData pair0244 pair1862 1862 pair_query1862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1862 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0244 pair1862 3 49 38 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0244.permutations
    pair_query1862.permutations (row_hnum_of_cached_queries integerGrams directData pair0244 pair1862 244 1862 25 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0244
    pair_query1862 holo_map025 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38 57 49 137 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0239 ordered_query3868 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    57 38 49 144 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0258 ordered_query2595 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 38 57 3 144 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3321 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 57 38 3 137 2 21 18 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3340 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0244_1893 :
    rowColumnCheck integerGrams directData pair0244 1893 = true :=
  row_decoded_column integerGrams directData pair0244 pair1893 1893 pair_query1893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1893 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair1893 3 49 39 60 0 0 0 0 0 pair_query0244.permutations pair_query1893.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair1893 244 1893 25 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1893 holo_map025 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 60 49 9 2 9 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 39 49 16 1 3 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 60 3 16 1 22 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3322 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 60 39 3 9 2 22 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3343 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0244_1919 :
    rowColumnCheck integerGrams directData pair0244 1919 = true :=
  row_decoded_column integerGrams directData pair0244 pair1919 1919 pair_query1919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0244 pair1919 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0244 pair1919 3 49 40 59 0 0 0 0 0 pair_query0244.permutations pair_query1919.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0244 pair1919 244 1919 25 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0244 pair_query1919 holo_map025 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 59 49 1 1 3 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 40 49 24 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query2729 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 40 59 3 24 2 22 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3323 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 40 3 1 1 22 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3342 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_0047 :
    rowColumnCheck integerGrams directData pair0245 47 = true :=
  row_decoded_column integerGrams directData pair0245 pair0047 47 pair_query0047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0047 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0245 pair0047 3 50 0 47 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0245.permutations
    pair_query0047.permutations (row_hnum_of_cached_queries integerGrams directData pair0245 pair0047 245 47 17 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0245
    pair_query0047 holo_map017 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 47 50 128 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    47 0 50 145 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0248 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 47 3 145 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3350
    ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 0 3 128 1 18 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3397 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0245_0114 :
    rowColumnCheck integerGrams directData pair0245 114 = true :=
  row_decoded_column integerGrams directData pair0245 pair0114 114 pair_query0114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0114 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0245 pair0114 3 50 1 48 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0245.permutations
    pair_query0114.permutations (row_hnum_of_cached_queries integerGrams directData pair0245 pair0114 245 114 17 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0245
    pair_query0114 holo_map017 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 48 50 136 1 30 28 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 48 1 50 153 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0249 ordered_query0117 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 1 48 3 153 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3351 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 48 1 3 136 1 38 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3398 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540 (by decide +kernel) )) scalar057_01)

theorem coefficient_0245_0180 :
    rowColumnCheck integerGrams directData pair0245 180 = true :=
  row_decoded_column integerGrams directData pair0245 pair0180 180 pair_query0180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0180 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0245 pair0180 3 50 2 49 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0245.permutations
    pair_query0180.permutations (row_hnum_of_cached_queries integerGrams directData pair0245 pair0180 245 180 17 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0245
    pair_query0180 holo_map017 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 49 50 8 1 30 28 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    49 2 50 25 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0250 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 49 3 25 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3352
    ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 2 3 8 1 38 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3399 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0245_0245 :
    rowColumnCheck integerGrams directData pair0245 245 = true :=
  row_decoded_column integerGrams directData pair0245 pair0245 245 pair_query0245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0245 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0245 pair0245 3 50 3 50 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0245.permutations
    pair_query0245.permutations (row_hnum_of_cached_queries integerGrams directData pair0245 pair0245 245 245 17 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0245
    pair_query0245 holo_map017 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 50 50 0 0 3 50 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 50 3 50 17 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0251 ordered_query0251 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 50 3 17 1 13 13 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3353 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 50 50 3 3 0 0 50 3 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3400 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3353 (by decide +kernel) )) scalar057_06)

theorem coefficient_0245_0309 :
    rowColumnCheck integerGrams directData pair0245 309 = true :=
  row_decoded_column integerGrams directData pair0245 pair0309 309 pair_query0309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0309 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245
    pair0309 3 50 4 51 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0245.permutations pair_query0309.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0245 pair0309 245 309 17 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0309 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 51 50 132 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 51 4 50 149 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0252 ordered_query0318 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 4 51 3 149 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3354 ordered_query3420 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 4 3 132 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0245_0552 :
    rowColumnCheck integerGrams directData pair0245 552 = true :=
  row_decoded_column integerGrams directData pair0245 pair0552 552 pair_query0552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0552 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245
    pair0552 3 50 8 52 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0245.permutations pair_query0552.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0245 pair0552 245 552 17 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0552 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 52 50 196 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 52 8 50 213 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0253 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 8 52 3 213 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3358 ordered_query3487 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 8 3 196 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0245_0779 :
    rowColumnCheck integerGrams directData pair0245 779 = true :=
  row_decoded_column integerGrams directData pair0245 pair0779 779 pair_query0779.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0779 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245
    pair0779 3 50 12 53 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0245.permutations pair_query0779.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0245 pair0779 245 779 17 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0779 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 53 50 192 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 53 12 50 209 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0254 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 12 53 3 209 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3362 ordered_query3554 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 12 3 192 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0245_0990 :
    rowColumnCheck integerGrams directData pair0245 990 = true :=
  row_decoded_column integerGrams directData pair0245 pair0990 990 pair_query0990.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair0990 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245
    pair0990 3 50 16 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0245.permutations pair_query0990.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0245 pair0990 245 990 17 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0245 pair_query0990 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 54 50 130 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 54 16 50 147 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0255 ordered_query1122 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 16 54 3 147 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3366 ordered_query3621 mixed_map147
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54 16 3 130 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3404 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0245_1320 :
    rowColumnCheck integerGrams directData pair0245 1320 = true :=
  row_decoded_column integerGrams directData pair0245 pair1320 1320 pair_query1320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1320 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245
    pair1320 3 50 23 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0245.permutations pair_query1320.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0245 pair1320 245 1320 17 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1320 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 55 50 162 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0224 ordered_query3735 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 55 23 50 179 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0256 ordered_query1591 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 23 55 3 179 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3373 ordered_query3688 mixed_map179
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 55 23 3 162 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3405 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0245_1601 :
    rowColumnCheck integerGrams directData pair0245 1601 = true :=
  row_decoded_column integerGrams directData pair0245 pair1601 1601 pair_query1601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1601 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245
    pair1601 3 50 30 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0245.permutations pair_query1601.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0245 pair1601 245 1601 17 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1601 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 56 50 160 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0231 ordered_query3802 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 56
    30 50 177 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0257 ordered_query2060 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 30 56 3 177 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3380 ordered_query3755 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 56
    30 3 160 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3406 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0245_1833 :
    rowColumnCheck integerGrams directData pair0245 1833 = true :=
  row_decoded_column integerGrams directData pair0245 pair1833 1833 pair_query1833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1833 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair1833 3 50 37 57 0 0 0 0 0 pair_query0245.permutations pair_query1833.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair1833 245 1833 17 1 3 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1833 holo_map017 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    37 57 50 129 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0238 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 57 37 50 144 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0258 ordered_query2529 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 57 3 144 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3387 ordered_query3822
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 37 3 129 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3407 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_1863 :
    rowColumnCheck integerGrams directData pair0245 1863 = true :=
  row_decoded_column integerGrams directData pair0245 pair1863 1863 pair_query1863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair1863 3 50 38 58 0 0 0 0 0 pair_query0245.permutations pair_query1863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair1863 245 1863 17 1 3 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1863 holo_map017 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    38 58 50 137 2 9 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 58 38 50 152 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query2596 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 58 3 152 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3388 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 58 38 3 137 2 23 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3408 ordered_query2549 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_1892 :
    rowColumnCheck integerGrams directData pair0245 1892 = true :=
  row_decoded_column integerGrams directData pair0245 pair1892 1892 pair_query1892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1892 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair1892 3 50 39 59 0 0 0 0 0 pair_query0245.permutations pair_query1892.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair1892 245 1892 17 1 3 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1892 holo_map017 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    39 59 50 9 2 9 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 59 39 50 24 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0260 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39 59 3 24 2 23 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3389 ordered_query3956
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 39 3 9 2 23 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3409 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_1920 :
    rowColumnCheck integerGrams directData pair0245 1920 = true :=
  row_decoded_column integerGrams directData pair0245 pair1920 1920 pair_query1920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair1920 3 50 40 60 0 0 0 0 0 pair_query0245.permutations pair_query1920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair1920 245 1920 17 1 3 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1920 holo_map017 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 60 50 1 1 3 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 40 50 16 1 3 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 60 3 16 1 23 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3390 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 40 3 1 1 23 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3410 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_1947 :
    rowColumnCheck integerGrams directData pair0245 1947 = true :=
  row_decoded_column integerGrams directData pair0245 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair1947 3 50 41 61 0 0 0 0 0 pair_query0245.permutations pair_query1947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair1947 245 1947 17 1 3 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1947 holo_map017 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    41 61 50 133 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query4137 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 41 50 148 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query2797 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 41 61 3 148 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3391 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 61 41 3 133 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3411 ordered_query2750 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_1973 :
    rowColumnCheck integerGrams directData pair0245 1973 = true :=
  row_decoded_column integerGrams directData pair0245 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1973 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair1973 3 50 42 62 0 0 0 0 0 pair_query0245.permutations pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair1973 245 1973 17 1 3 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    42 62 50 197 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 42 50 212 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query2864 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 42 62 3 212 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3392 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 62 42 3 197 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3412 ordered_query2817 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_1998 :
    rowColumnCheck integerGrams directData pair0245 1998 = true :=
  row_decoded_column integerGrams directData pair0245 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair1998 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair1998 3 50 43 63 0 0 0 0 0 pair_query0245.permutations pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair1998 245 1998 17 1 3 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    43 63 50 193 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0244 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 63 43 50 208 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0264 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 43 63 3 208 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3393 ordered_query4224 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 63 43 3 193 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3413 ordered_query2884 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_2022 :
    rowColumnCheck integerGrams directData pair0245 2022 = true :=
  row_decoded_column integerGrams directData pair0245 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair2022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair2022 3 50 44 64 0 0 0 0 0 pair_query0245.permutations pair_query2022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair2022 245 2022 17 1 3 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query2022 holo_map017 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    44 64 50 131 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query4338 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 64 44 50 146 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query2998 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 44 64 3 146 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3394 ordered_query4291
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 64 44 3 131 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3414 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_2045 :
    rowColumnCheck integerGrams directData pair0245 2045 = true :=
  row_decoded_column integerGrams directData pair0245 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair2045 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair2045 3 50 45 65 0 0 0 0 0 pair_query0245.permutations pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair2045 245 2045 17 1 3 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    45 65 50 163 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query4405 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 45 50 178 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query3065 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 45 65 3 178 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3395 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 65 45 3 163 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3415 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0245_2067 :
    rowColumnCheck integerGrams directData pair0245 2067 = true :=
  row_decoded_column integerGrams directData pair0245 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0245 pair2067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0245 pair2067 3 50 46 66 0 0 0 0 0 pair_query0245.permutations pair_query2067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0245 pair2067 245 2067 17 1 3 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0245 pair_query2067 holo_map017 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    46 66 50 161 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query4472 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 46 50 176 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query3132 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 46 66 3 176 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3396 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 66 46 3 161 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3416 ordered_query3085 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0246_0246 :
    rowColumnCheck integerGrams directData pair0246 246 = true :=
  row_decoded_column integerGrams directData pair0246 pair0246 246 pair_query0246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0246 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0246 pair0246 3 51 3 51 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0246.permutations
    pair_query0246.permutations (row_hnum_of_cached_queries integerGrams directData pair0246 pair0246 246 246 149 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0246
    pair_query0246 holo_map149 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 51 51 0 0 3 51 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0252 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 51 3 51 149 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0252 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3 51 3 149 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3420 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    51 3 3 0 0 51 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3468 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3420 (by decide +kernel) )) scalar030_06)

theorem coefficient_0246_0308 :
    rowColumnCheck integerGrams directData pair0246 308 = true :=
  row_decoded_column integerGrams directData pair0246 pair0308 308 pair_query0308.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0308 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0246
    pair0308 3 51 4 50 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0246.permutations pair_query0308.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0246 pair0308 246 308 149 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0308 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 50 51 132 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 4 51 17 1 3 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0251 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 50 3 17 1 14 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3421
    ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 4 3 132 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0246_0369 :
    rowColumnCheck integerGrams directData pair0246 369 = true :=
  row_decoded_column integerGrams directData pair0246 pair0369 369 pair_query0369.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0369 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0246 pair0369 3 51 5 49 0 0 0 0 0 pair_query0246.permutations pair_query0369.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0246 pair0369 246 369 149 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0369 holo_map149 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5
    49 51 140 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 5 51 25 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 49 3 25 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3422 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 5 3 140 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0246_0429 :
    rowColumnCheck integerGrams directData pair0246 429 = true :=
  row_decoded_column integerGrams directData pair0246 pair0429 429 pair_query0429.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0429 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0246 pair0429 3 51 6 48 0 0 0 0 0 pair_query0246.permutations pair_query0429.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0246 pair0429 246 429 149 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0429 holo_map149 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    48 51 12 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 48 6 51 153 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 48 3 153 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3423 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 6 3 12 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0246_0488 :
    rowColumnCheck integerGrams directData pair0246 488 = true :=
  row_decoded_column integerGrams directData pair0246 pair0488 488 pair_query0488.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0488 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0246
    pair0488 3 51 7 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0246.permutations pair_query0488.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0246 pair0488 246 488 149 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0488 holo_map149
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 47 51 4 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0208
    ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 7 51 145 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0248 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 7 47 3 145 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3424 ordered_query3152 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 7 3 4 1 18 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3464 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0246_0724 :
    rowColumnCheck integerGrams directData pair0246 724 = true :=
  row_decoded_column integerGrams directData pair0246 pair0724 724 pair_query0724.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0724 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0246 pair0724 3 51 11 53 0 0 0 0 0 pair_query0246.permutations pair_query0724.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0246 pair0724 246 724 149 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0724 holo_map149 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 53
    51 68 1 3 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 53 11 51 209 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 53 3 209 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3428 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 11 3 68 1 28 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0246_0937 :
    rowColumnCheck integerGrams directData pair0246 937 = true :=
  row_decoded_column integerGrams directData pair0246 pair0937 937 pair_query0937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair0937 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0246 pair0937 3 51 15 52 0 0 0 0 0 pair_query0246.permutations pair_query0937.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0246 pair0937 246 937 149 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0246 pair_query0937 holo_map149 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 52
    51 64 1 3 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 52 15 51 213 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 52 3 213 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3432 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 15 3 64 1 38 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0246_1921 :
    rowColumnCheck integerGrams directData pair0246 1921 = true :=
  row_decoded_column integerGrams directData pair0246 pair1921 1921 pair_query1921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair1921 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0246 pair1921 3 51 40 61 0 0 0 0 0 pair_query0246.permutations pair_query1921.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0246 pair1921 246 1921 149 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0246 pair_query1921 holo_map149 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 61 51 1 1 3 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 61 40 51 148 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0262 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 61 3 148 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3457 ordered_query4090 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 40 3 1 1 24 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3478 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0246_1946 :
    rowColumnCheck integerGrams directData pair0246 1946 = true :=
  row_decoded_column integerGrams directData pair0246 pair1946 1946 pair_query1946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0246 pair1946 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0246 pair1946 3 51 41 60 0 0 0 0 0 pair_query0246.permutations pair_query1946.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0246 pair1946 246 1946 149 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0246 pair_query1946 holo_map149 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    41 60 51 133 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0242 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 41 51 16 1 3 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 60 3 16 1 24 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 60 41 3 133 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3477 ordered_query2750 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0247_0247 :
    rowColumnCheck integerGrams directData pair0247 247 = true :=
  row_decoded_column integerGrams directData pair0247 pair0247 247 pair_query0247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0247 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0247 pair0247 3 52 3 52 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0247.permutations
    pair_query0247.permutations (row_hnum_of_cached_queries integerGrams directData pair0247 pair0247 247 247 213 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0247
    pair_query0247 holo_map213 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 52 52 0 0 3 52 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0253 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 52 3 52 213 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0253 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 52 3 213 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3487 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    52 3 3 0 0 52 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3536 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3487 (by decide +kernel) )) scalar030_06)

theorem coefficient_0247_0494 :
    rowColumnCheck integerGrams directData pair0247 494 = true :=
  row_decoded_column integerGrams directData pair0247 pair0494 494 pair_query0494.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0494 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0247 pair0494 3 52 7 53 0 0 0 0 0 pair_query0247.permutations pair_query0494.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0247 pair0494 247 494 213 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0494 holo_map213 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    53 52 4 1 3 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 53 7 52 209 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0254 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 53 3 209 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3491 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 7 3 4 1 28 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0247_0550 :
    rowColumnCheck integerGrams directData pair0247 550 = true :=
  row_decoded_column integerGrams directData pair0247 pair0550 550 pair_query0550.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0550 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0247
    pair0550 3 52 8 50 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0247.permutations pair_query0550.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0247 pair0550 247 550 213 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0550 holo_map213
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 50 52 196 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 8 52 17 1 3 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0251 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 50 3 17 1 15 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3492
    ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 8 3 196 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0247_0607 :
    rowColumnCheck integerGrams directData pair0247 607 = true :=
  row_decoded_column integerGrams directData pair0247 pair0607 607 pair_query0607.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0607 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0247 pair0607 3 52 9 49 0 0 0 0 0 pair_query0247.permutations pair_query0607.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0247 pair0607 247 607 213 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0607 holo_map213 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9
    49 52 204 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 9 52 25 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 49 3 25 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3493 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 9 3 204 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0247_0663 :
    rowColumnCheck integerGrams directData pair0247 663 = true :=
  row_decoded_column integerGrams directData pair0247 pair0663 663 pair_query0663.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0663 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0247 pair0663 3 52 10 48 0 0 0 0 0 pair_query0247.permutations pair_query0663.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0247 pair0663 247 663 213 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0663 holo_map213 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10
    48 52 76 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 48 10 52 153 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 48 3 153 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3494 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 10 3 76 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0247_0718 :
    rowColumnCheck integerGrams directData pair0247 718 = true :=
  row_decoded_column integerGrams directData pair0247 pair0718 718 pair_query0718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0718 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0247
    pair0718 3 52 11 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0247.permutations pair_query0718.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0247 pair0718 247 718 213 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0718 holo_map213
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 47 52 68 1 3 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0212 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 11 52 145 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0248 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 11 47 3 145 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3495 ordered_query3152 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 11 3 68 1 18 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3531 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0733 (by decide +kernel) )) scalar030_03)

theorem coefficient_0247_0936 :
    rowColumnCheck integerGrams directData pair0247 936 = true :=
  row_decoded_column integerGrams directData pair0247 pair0936 936 pair_query0936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair0936 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0247 pair0936 3 52 15 51 0 0 0 0 0 pair_query0247.permutations pair_query0936.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0247 pair0936 247 936 213 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0247 pair_query0936 holo_map213 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15
    51 52 64 1 3 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0158 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 51 15 52 149 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 51 3 149 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3499 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 15 3 64 1 28 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1133 (by decide +kernel) )) scalar065_10)

theorem coefficient_0247_1922 :
    rowColumnCheck integerGrams directData pair0247 1922 = true :=
  row_decoded_column integerGrams directData pair0247 pair1922 1922 pair_query1922.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair1922 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0247 pair1922 3 52 40 62 0 0 0 0 0 pair_query0247.permutations pair_query1922.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0247 pair1922 247 1922 213 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0247 pair_query1922 holo_map213 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    40 62 52 1 1 3 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0241 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 62 40 52 212 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0263 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 62 3 212 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3524 ordered_query4157 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 40 3 1 1 25 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3546 ordered_query2683
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) )) scalar065_10)

theorem coefficient_0247_1971 :
    rowColumnCheck integerGrams directData pair0247 1971 = true :=
  row_decoded_column integerGrams directData pair0247 pair1971 1971 pair_query1971.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0247 pair1971 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0247 pair1971 3 52 42 60 0 0 0 0 0 pair_query0247.permutations pair_query1971.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0247 pair1971 247 1971 213 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0247 pair_query1971 holo_map213 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    42 60 52 197 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0243 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 60 42 52 16 1 3 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0261 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 60 3 16 1 25 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query4023
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 60 42 3 197 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3544 ordered_query2817 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0248_0248 :
    rowColumnCheck integerGrams directData pair0248 248 = true :=
  row_decoded_column integerGrams directData pair0248 pair0248 248 pair_query0248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0248 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0248 pair0248 3 53 3 53 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0248.permutations
    pair_query0248.permutations (row_hnum_of_cached_queries integerGrams directData pair0248 pair0248 248 248 209 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0248
    pair_query0248 holo_map209 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 53 53 0 0 3 53 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0254 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 53 3 53 209 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0254 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 53 3 209 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3554 ordered_query3554 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    53 3 3 0 0 53 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3604 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3554 (by decide +kernel) )) scalar030_06)

theorem coefficient_0248_0493 :
    rowColumnCheck integerGrams directData pair0248 493 = true :=
  row_decoded_column integerGrams directData pair0248 pair0493 493 pair_query0493.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0493 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0248 pair0493 3 53 7 52 0 0 0 0 0 pair_query0248.permutations pair_query0493.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0248 pair0493 248 493 209 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0493 holo_map209 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    52 53 4 1 3 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 52 7 53 213 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0253 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 52 3 213 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3558 ordered_query3487 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 7 3 4 1 38 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0248_0722 :
    rowColumnCheck integerGrams directData pair0248 722 = true :=
  row_decoded_column integerGrams directData pair0248 pair0722 722 pair_query0722.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0722 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0248 pair0722 3 53 11 51 0 0 0 0 0 pair_query0248.permutations pair_query0722.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0248 pair0722 248 722 209 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0722 holo_map209 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11
    51 53 68 1 3 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 51 11 53 149 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0252 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 51 3 149 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3562 ordered_query3420 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 11 3 68 1 38 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1533 (by decide +kernel) )) scalar065_10)

theorem coefficient_0248_0776 :
    rowColumnCheck integerGrams directData pair0248 776 = true :=
  row_decoded_column integerGrams directData pair0248 pair0776 776 pair_query0776.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0776 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0248
    pair0776 3 53 12 50 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0248.permutations pair_query0776.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0248 pair0776 248 776 209 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0776 holo_map209
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 50 53 192 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 50 12 53 17 1 3 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0251 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12 50 3 17 1 16 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3563
    ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 12 3 192 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0248_0829 :
    rowColumnCheck integerGrams directData pair0248 829 = true :=
  row_decoded_column integerGrams directData pair0248 pair0829 829 pair_query0829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0829 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0248 pair0829 3 53 13 49 0 0 0 0 0 pair_query0248.permutations pair_query0829.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0248 pair0829 248 829 209 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0829 holo_map209 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13
    49 53 200 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 49 13 53 25 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 49 3 25 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3564 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 13 3 200 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0874
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

theorem coefficient_0248_0881 :
    rowColumnCheck integerGrams directData pair0248 881 = true :=
  row_decoded_column integerGrams directData pair0248 pair0881 881 pair_query0881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0248 pair0881 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0248 pair0881 3 53 14 48 0 0 0 0 0 pair_query0248.permutations pair_query0881.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0248 pair0881 248 881 209 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0248 pair_query0881 holo_map209 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 14
    48 53 72 2 9 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 48 14 53 153 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 48 3 153 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3565 ordered_query3219 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 14 3 72 2 15 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
