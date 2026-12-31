/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch005.coefficient_0220_0024
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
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

theorem coefficient_0220_0024 :
    rowColumnCheck integerGrams directData pair0220 24 = true :=
  row_decoded_column integerGrams directData pair0220 pair0024 24 pair_query0024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0024 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair0024 3 25 0 24 0 0 0 0 0 pair_query0220.permutations pair_query0024.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair0024 220 24 42 2 9 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query0024 holo_map042 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 24
    25 128 1 10 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0201 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0435 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 24 0 25 170 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query0025 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 0 24 3 170 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1675 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 0 3 128 1 25 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1699 ordered_query0003 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1000 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_0089 :
    rowColumnCheck integerGrams directData pair0220 89 = true :=
  row_decoded_column integerGrams directData pair0220 pair0089 89 pair_query0089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair0089 3 25 1 23 0 0 0 0 0 pair_query0220.permutations pair_query0089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair0089 220 89 42 2 9 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query0089 holo_map042 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 23
    25 136 1 30 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1205 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 23 1 25 162 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0224 ordered_query0092 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 1 23 3 162 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1676 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 1 3 136 1 15 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1698 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0620 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_0157 :
    rowColumnCheck integerGrams directData pair0220 157 = true :=
  row_decoded_column integerGrams directData pair0220 pair0157 157 pair_query0157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0157 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0220 pair0157 3 25 2 26 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0220.permutations
    pair_query0157.permutations (row_hnum_of_cached_queries integerGrams directData pair0220 pair0157 220 157 42 2 9 8 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0220
    pair_query0157 holo_map042 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 26 25 8 1 30 35 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    26 2 25 34 1 3 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0227 ordered_query0159 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 2 26 3 34 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query1677 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 26 2 3 8 1 25 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1701 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1020 (by decide +kernel) )) scalar030_02)

theorem coefficient_0220_0220 :
    rowColumnCheck integerGrams directData pair0220 220 = true :=
  row_decoded_column integerGrams directData pair0220 pair0220 220 pair_query0220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0220 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0220 pair0220 3 25 3 25 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0220.permutations
    pair_query0220.permutations (row_hnum_of_cached_queries integerGrams directData pair0220 pair0220 220 220 42 2 9 9 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0220
    pair_query0220 holo_map042 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 25 25 0 0 3 25 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 25 3 25 42 2 9 9 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0226 ordered_query0226 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 3 25 3 42 2 18 18 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1678 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    25 3 3 0 0 25 3 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1700 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1678 (by decide +kernel) )) scalar047_03)

theorem coefficient_0220_0347 :
    rowColumnCheck integerGrams directData pair0220 347 = true :=
  row_decoded_column integerGrams directData pair0220 pair0347 347 pair_query0347.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0347 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair0347 3 25 5 27 0 0 0 0 0 pair_query0220.permutations pair_query0347.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair0347 220 347 42 2 9 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query0347 holo_map042 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 27
    25 140 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 27 5 25 166 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query0360 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 5 27 3 166 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1680 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 5 3 140 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_0586 :
    rowColumnCheck integerGrams directData pair0220 586 = true :=
  row_decoded_column integerGrams directData pair0220 pair0586 586 pair_query0586.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0586 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair0586 3 25 9 28 0 0 0 0 0 pair_query0220.permutations pair_query0586.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair0586 220 586 42 2 9 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query0586 holo_map042 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 28
    25 204 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 28 9 25 230 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query0628 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 9 28 3 230 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1684 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 9 3 204 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_0809 :
    rowColumnCheck integerGrams directData pair0220 809 = true :=
  row_decoded_column integerGrams directData pair0220 pair0809 809 pair_query0809.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0809 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair0809 3 25 13 29 0 0 0 0 0 pair_query0220.permutations pair_query0809.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair0809 220 809 42 2 9 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query0809 holo_map042 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13 29
    25 200 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 29 13 25 226 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query0896 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 13 29 3 226 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1688 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 29 13 3 200 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1704 ordered_query0874 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_0967 :
    rowColumnCheck integerGrams directData pair0220 967 = true :=
  row_decoded_column integerGrams directData pair0220 pair0967 967 pair_query0967.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair0967 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220
    pair0967 3 25 16 31 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0220.permutations pair_query0967.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0220 pair0967 220 967 42 2 9 10 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0220 pair_query0967 holo_map042
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 31 25 130 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0217 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31 16 25 168 2 9 24 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0232 ordered_query1097 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 16 31 3 168 2 21 18 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1691
    ordered_query2080 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 16 3 130 2 22 10
    28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1706 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0220_1016 :
    rowColumnCheck integerGrams directData pair0220 1016 = true :=
  row_decoded_column integerGrams directData pair0220 pair1016 1016 pair_query1016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair1016 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0220 pair1016 3 25 17 30 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0220.permutations
    pair_query1016.permutations (row_hnum_of_cached_queries integerGrams directData pair0220 pair1016 220 1016 42 2 9 11 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0220
    pair_query1016 holo_map042 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17 30 25 138 2 9 24 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0218 ordered_query2035 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    30 17 25 160 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0231 ordered_query1164 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 17 30 3 160 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query1692 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 30 17 3 138 2 21 18 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1705 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0606 (by decide +kernel) )) scalar030_00)

theorem coefficient_0220_1068 :
    rowColumnCheck integerGrams directData pair0220 1068 = true :=
  row_decoded_column integerGrams directData pair0220 pair1068 1068 pair_query1068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair1068 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair1068 3 25 18 33 0 0 0 0 0 pair_query0220.permutations pair_query1068.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair1068 220 1068 42 2 9 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query1068 holo_map042 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 33 25 10 2 9 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query2236 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 18 25 32 1 3 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1231 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 33 3 32 1 22 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1693 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 33 18 3 10 2 22 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1708 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_1115 :
    rowColumnCheck integerGrams directData pair0220 1115 = true :=
  row_decoded_column integerGrams directData pair0220 pair1115 1115 pair_query1115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair1115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair1115 3 25 19 32 0 0 0 0 0 pair_query0220.permutations pair_query1115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair1115 220 1115 42 2 9 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query1115 holo_map042 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 32 25 2 1 3 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 19 25 40 2 9 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query1298 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 19 32 3 40 2 22 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1694 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 19 3 2 1 22 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1707 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_1850 :
    rowColumnCheck integerGrams directData pair0220 1850 = true :=
  row_decoded_column integerGrams directData pair0220 pair1850 1850 pair_query1850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair1850 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair1850 3 25 38 45 0 0 0 0 0 pair_query0220.permutations pair_query1850.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair1850 220 1850 42 2 9 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query1850 holo_map042 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38
    45 25 137 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0239 ordered_query3040 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 45 38 25 163 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0246 ordered_query2571 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 38 45 3 163 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1713 ordered_query3018 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 45 38 3 137 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1720 ordered_query2549 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_2095 :
    rowColumnCheck integerGrams directData pair0220 2095 = true :=
  row_decoded_column integerGrams directData pair0220 pair2095 2095 pair_query2095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair2095 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair2095 3 25 48 55 0 0 0 0 0 pair_query0220.permutations pair_query2095.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair2095 220 2095 42 2 9 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query2095 holo_map042 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48
    55 25 153 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0249 ordered_query3710 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 55 48 25 179 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0256 ordered_query3241 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 48 55 3 179 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1723 ordered_query3688 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 55 48 3 153 2 6 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1730 ordered_query3219 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0220_2240 :
    rowColumnCheck integerGrams directData pair0220 2240 = true :=
  row_decoded_column integerGrams directData pair0220 pair2240 2240 pair_query2240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0220 pair2240 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0220 pair2240 3 25 58 65 0 0 0 0 0 pair_query0220.permutations pair_query2240.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0220 pair2240 220 2240 42 2 9 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0220 pair_query2240 holo_map042 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58
    65 25 152 2 9 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0259 ordered_query4380 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0267 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 65 58 25 178 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0266 ordered_query3911 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 58 65 3 178 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1733 ordered_query4358
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 65 58 3 152 2 6 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1740 ordered_query3889 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0186 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_0023 :
    rowColumnCheck integerGrams directData pair0221 23 = true :=
  row_decoded_column integerGrams directData pair0221 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair0023 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0221 pair0023 3 26 0 23 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0221.permutations
    pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData pair0221 pair0023 221 23 34 1 3 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0221
    pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 23 26 128 1 10 5 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    23 0 26 162 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0224 ordered_query0026 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 0 23 3 162 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1742
    ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 0 3 128 1 15 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1765 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0600
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0221_0090 :
    rowColumnCheck integerGrams directData pair0221 90 = true :=
  row_decoded_column integerGrams directData pair0221 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair0090 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0221 pair0090 3 26 1 24 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0221.permutations
    pair_query0090.permutations (row_hnum_of_cached_queries integerGrams directData pair0221 pair0090 221 90 34 1 3 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0221
    pair_query0090 holo_map034 holo_dim1 holo_nums1 entry_holo1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1 24 26 136 1 30 25 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0202 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1225 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 24 1 26 170 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0225 ordered_query0093 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 1 24 3 170 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1743 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 24 1 3 136 1 35 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1766 ordered_query0070 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1420 (by decide +kernel) )) scalar057_01)

theorem coefficient_0221_0156 :
    rowColumnCheck integerGrams directData pair0221 156 = true :=
  row_decoded_column integerGrams directData pair0221 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair0156 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0221 pair0156 3 26 2 25 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0221.permutations
    pair_query0156.permutations (row_hnum_of_cached_queries integerGrams directData pair0221 pair0156 221 156 34 1 3 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0221
    pair_query0156 holo_map034 holo_dim1 holo_nums1 entry_holo1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2 25 26 8 1 30 25 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0203 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 2 26 42 2 9 8 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0226 ordered_query0160 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 2 25 3 42 2 19 18 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1744
    ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 2 3 8 1 35 20 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1767 ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1420
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0221_0221 :
    rowColumnCheck integerGrams directData pair0221 221 = true :=
  row_decoded_column integerGrams directData pair0221 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair0221 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0221 pair0221 3 26 3 26 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0221.permutations
    pair_query0221.permutations (row_hnum_of_cached_queries integerGrams directData pair0221 pair0221 221 221 34 1 3 3 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0221
    pair_query0221 holo_map034 holo_dim1 holo_nums1 entry_holo1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 26 26 0 0 3 26 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0227 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 26 3 26 34 1 3 3 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0227 ordered_query0227 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 26 3 34 1 13 13 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query1745 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0533 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 26 3 3 0 0 26 3 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1768 ordered_query0204
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1745 (by decide +kernel) )) scalar057_06)

theorem coefficient_0221_0285 :
    rowColumnCheck integerGrams directData pair0221 285 = true :=
  row_decoded_column integerGrams directData pair0221 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair0285 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221
    pair0285 3 26 4 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0221.permutations pair_query0285.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0221 pair0285 221 285 34 1 3 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0221 pair_query0285 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 27 26 132 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 27 4 26 166 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0228 ordered_query0294 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 26 4 27 3 166 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1746 ordered_query1812 mixed_map166
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 4 3 132 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1769 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0221_0528 :
    rowColumnCheck integerGrams directData pair0221 528 = true :=
  row_decoded_column integerGrams directData pair0221 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair0528 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221
    pair0528 3 26 8 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0221.permutations pair_query0528.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0221 pair0528 221 528 34 1 3 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0221 pair_query0528 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 28 26 196 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 28 8 26 230 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0229 ordered_query0562 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 26 8 28 3 230 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1750 ordered_query1879 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 8 3 196 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1770 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0221_0755 :
    rowColumnCheck integerGrams directData pair0221 755 = true :=
  row_decoded_column integerGrams directData pair0221 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair0755 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221
    pair0755 3 26 12 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0221.permutations pair_query0755.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0221 pair0755 221 755 34 1 3 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0221 pair_query0755 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 29 26 192 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 29 12 26 226 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0230 ordered_query0830 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 26 12 29 3 226 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1754 ordered_query1946 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 12 3 192 2 3 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_0221_0966 :
    rowColumnCheck integerGrams directData pair0221 966 = true :=
  row_decoded_column integerGrams directData pair0221 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair0966 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair0966 3 26 16 30 0 0 0 0 0 pair_query0221.permutations pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair0966 221 966 34 1 3 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    16 30 26 130 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0217 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 30 16 26 160 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0231 ordered_query1098 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 16 30 3 160 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1758 ordered_query2013
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 16 3 130 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1772 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_1017 :
    rowColumnCheck integerGrams directData pair0221 1017 = true :=
  row_decoded_column integerGrams directData pair0221 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair1017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair1017 3 26 17 31 0 0 0 0 0 pair_query0221.permutations pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair1017 221 1017 34 1 3 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    17 31 26 138 2 9 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0218 ordered_query2103 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 31 17 26 168 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query1165 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 17 31 3 168 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1759 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 31 17 3 138 2 23 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1773 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_1067 :
    rowColumnCheck integerGrams directData pair0221 1067 = true :=
  row_decoded_column integerGrams directData pair0221 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair1067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair1067 3 26 18 32 0 0 0 0 0 pair_query0221.permutations pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair1067 221 1067 34 1 3 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    18 32 26 10 2 9 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query2170 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 18 26 40 2 9 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query1232 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 18 32 3 40 2 23 18 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1760 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 32 18 3 10 2 23 18 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1774 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_1116 :
    rowColumnCheck integerGrams directData pair0221 1116 = true :=
  row_decoded_column integerGrams directData pair0221 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair1116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair1116 3 26 19 33 0 0 0 0 0 pair_query0221.permutations pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair1116 221 1116 34 1 3 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 33 26 2 1 3 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 19 26 32 1 3 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1299 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 33 3 32 1 23 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1761 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 19 3 2 1 23 13 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1775 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0933 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_1164 :
    rowColumnCheck integerGrams directData pair0221 1164 = true :=
  row_decoded_column integerGrams directData pair0221 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair1164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair1164 3 26 20 34 0 0 0 0 0 pair_query0221.permutations pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair1164 221 1164 34 1 3 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    20 34 26 134 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 20 26 164 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query1366 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 34 3 164 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1762 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 20 3 134 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1776 ordered_query1343 mixed_map134
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_1211 :
    rowColumnCheck integerGrams directData pair0221 1211 = true :=
  row_decoded_column integerGrams directData pair0221 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair1211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair1211 3 26 21 35 0 0 0 0 0 pair_query0221.permutations pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair1211 221 1211 34 1 3 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    21 35 26 198 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 21 26 228 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query1433 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 21 35 3 228 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1763 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 21 3 198 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1777 ordered_query1410 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_1257 :
    rowColumnCheck integerGrams directData pair0221 1257 = true :=
  row_decoded_column integerGrams directData pair0221 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair1257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair1257 3 26 22 36 0 0 0 0 0 pair_query0221.permutations pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair1257 221 1257 34 1 3 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    22 36 26 194 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 22 26 224 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query1500 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 22 36 3 224 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1764 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 22 3 194 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1778 ordered_query1477 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_1821 :
    rowColumnCheck integerGrams directData pair0221 1821 = true :=
  row_decoded_column integerGrams directData pair0221 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair1821 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221
    pair1821 3 26 37 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0221.permutations pair_query1821.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0221 pair1821 221 1821 34 1 3 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0221 pair_query1821 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 45 26 129 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0238 ordered_query3041 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 45 37 26 163 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0246 ordered_query2505 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 26 37 45 3 163 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1779 ordered_query3018 mixed_map163
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 45 37 3 129 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1787 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0221_2004 :
    rowColumnCheck integerGrams directData pair0221 2004 = true :=
  row_decoded_column integerGrams directData pair0221 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair2004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair2004 3 26 44 46 0 0 0 0 0 pair_query0221.permutations pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair2004 221 2004 34 1 3 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    44 46 26 131 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0245 ordered_query3108 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 46 44 26 161 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0247 ordered_query2974 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 44 46 3 161 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1786 ordered_query3085
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 46 44 3 131 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1788 ordered_query2951 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_2076 :
    rowColumnCheck integerGrams directData pair0221 2076 = true :=
  row_decoded_column integerGrams directData pair0221 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair2076 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221
    pair2076 3 26 47 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0221.permutations pair_query2076.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0221 pair2076 221 2076 34 1 3 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0221 pair_query2076 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 55 26 145 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0248 ordered_query3711 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 55 47 26 179 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0256 ordered_query3175 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 26 47 55 3 179 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1789 ordered_query3688 mixed_map179
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 55 47 3 145 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1797 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0221_2189 :
    rowColumnCheck integerGrams directData pair0221 2189 = true :=
  row_decoded_column integerGrams directData pair0221 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair2189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair2189 3 26 54 56 0 0 0 0 0 pair_query0221.permutations pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair2189 221 2189 34 1 3 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    54 56 26 147 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0255 ordered_query3778 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 56 54 26 177 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0257 ordered_query3644 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 54 56 3 177 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1796 ordered_query3755
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 56 54 3 147 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1798 ordered_query3621 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0221_2231 :
    rowColumnCheck integerGrams directData pair0221 2231 = true :=
  row_decoded_column integerGrams directData pair0221 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair2231 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221
    pair2231 3 26 57 65 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0221.permutations pair_query2231.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0221 pair2231 221 2231 34 1 3 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0221 pair_query2231 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 65 26 144 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0258 ordered_query4381 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 65
    57 26 178 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0266 ordered_query3845 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 57 65 3 178 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query1799 ordered_query4358 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 65
    57 3 144 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1807 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0221_2274 :
    rowColumnCheck integerGrams directData pair0221 2274 = true :=
  row_decoded_column integerGrams directData pair0221 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0221 pair2274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0221 pair2274 3 26 64 66 0 0 0 0 0 pair_query0221.permutations pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0221 pair2274 221 2274 34 1 3 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0221 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    64 66 26 146 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0265 ordered_query4448 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 66 64 26 176 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0267 ordered_query4314 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 64 66 3 176 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1806 ordered_query4425
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 66 64 3 146 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1808 ordered_query4291 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0222_0222 :
    rowColumnCheck integerGrams directData pair0222 222 = true :=
  row_decoded_column integerGrams directData pair0222 pair0222 222 pair_query0222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair0222 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0222 pair0222 3 27 3 27 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0222.permutations
    pair_query0222.permutations (row_hnum_of_cached_queries integerGrams directData pair0222 pair0222 222 222 166 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0222
    pair_query0222 holo_map166 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 27 27 0 0 3 27 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 27 3 27 166 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0228 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3 27 3 166 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1812 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    27 3 3 0 0 27 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1836 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1812 (by decide +kernel) )) scalar030_06)

theorem coefficient_0222_0284 :
    rowColumnCheck integerGrams directData pair0222 284 = true :=
  row_decoded_column integerGrams directData pair0222 pair0284 284 pair_query0284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair0284 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0222
    pair0284 3 27 4 26 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0222.permutations pair_query0284.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0222 pair0284 222 284 166 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0222 pair_query0284 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 4 26 27 132 2 1 3 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0205 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 4 27 34 1 3 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0227 ordered_query0295 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 26 3 34 1 14 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1813
    ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 4 3 132 2 12 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1835 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0222_0345 :
    rowColumnCheck integerGrams directData pair0222 345 = true :=
  row_decoded_column integerGrams directData pair0222 pair0345 345 pair_query0345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair0345 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0222 pair0345 3 27 5 25 0 0 0 0 0 pair_query0222.permutations pair_query0345.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0222 pair0345 222 345 166 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0222 pair_query0345 holo_map166 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5
    25 27 140 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0206 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 25 5 27 42 2 9 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query0362 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 5 25 3 42 2 11 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1814 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 5 3 140 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1834 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_0222_0405 :
    rowColumnCheck integerGrams directData pair0222 405 = true :=
  row_decoded_column integerGrams directData pair0222 pair0405 405 pair_query0405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair0405 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0222 pair0405 3 27 6 24 0 0 0 0 0 pair_query0222.permutations pair_query0405.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0222 pair0405 222 405 166 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0222 pair_query0405 holo_map166 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6
    24 27 12 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 24 6 27 170 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query0429 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 6 24 3 170 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1815 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 6 3 12 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0405 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_0222_0464 :
    rowColumnCheck integerGrams directData pair0222 464 = true :=
  row_decoded_column integerGrams directData pair0222 pair0464 464 pair_query0464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair0464 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0222
    pair0464 3 27 7 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0222.permutations pair_query0464.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0222 pair0464 222 464 166 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0222 pair_query0464 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 23 27 4 1 3 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0208
    ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 7 27 162 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0224 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 27 7 23 3 162 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1816 ordered_query1544 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 7 3 4 1 15 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1832 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) )) scalar030_03)

theorem coefficient_0222_0700 :
    rowColumnCheck integerGrams directData pair0222 700 = true :=
  row_decoded_column integerGrams directData pair0222 pair0700 700 pair_query0700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair0700 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0222 pair0700 3 27 11 29 0 0 0 0 0 pair_query0222.permutations pair_query0700.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0222 pair0700 222 700 166 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0222 pair_query0700 holo_map166 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 29
    27 68 1 3 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 29 11 27 226 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query0764 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 29 3 226 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1820 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 11 3 68 1 25 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1838 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) )) scalar065_10)

theorem coefficient_0222_0913 :
    rowColumnCheck integerGrams directData pair0222 913 = true :=
  row_decoded_column integerGrams directData pair0222 pair0913 913 pair_query0913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair0913 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0222 pair0913 3 27 15 28 0 0 0 0 0 pair_query0222.permutations pair_query0913.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0222 pair0913 222 913 166 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0222 pair_query0913 holo_map166 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 28
    27 64 1 3 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 28 15 27 230 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 28 3 230 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1824 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 28 15 3 64 1 35 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1837 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0222_1117 :
    rowColumnCheck integerGrams directData pair0222 1117 = true :=
  row_decoded_column integerGrams directData pair0222 pair1117 1117 pair_query1117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair1117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0222 pair1117 3 27 19 34 0 0 0 0 0 pair_query0222.permutations pair_query1117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0222 pair1117 222 1117 166 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0222 pair_query1117 holo_map166 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 34 27 2 1 3 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 34 19 27 164 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0235 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 34 3 164 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1828 ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 19 3 2 1 24 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1843 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) )) scalar065_10)

theorem coefficient_0222_1163 :
    rowColumnCheck integerGrams directData pair0222 1163 = true :=
  row_decoded_column integerGrams directData pair0222 pair1163 1163 pair_query1163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0222 pair1163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0222 pair1163 3 27 20 33 0 0 0 0 0 pair_query0222.permutations pair_query1163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0222 pair1163 222 1163 166 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0222 pair_query1163 holo_map166 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    20 33 27 134 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0221 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 20 27 32 1 3 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1367 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 33 3 32 1 24 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0973 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 20 3 134 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1842 ordered_query1343 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0223_0223 :
    rowColumnCheck integerGrams directData pair0223 223 = true :=
  row_decoded_column integerGrams directData pair0223 pair0223 223 pair_query0223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair0223 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0223 pair0223 3 28 3 28 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0223.permutations
    pair_query0223.permutations (row_hnum_of_cached_queries integerGrams directData pair0223 pair0223 223 223 230 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0223
    pair_query0223 holo_map230 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 28 28 0 0 3 28 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 28 3 28 230 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0229 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3 28 3 230 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1879 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    28 3 3 0 0 28 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1904 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1879 (by decide +kernel) )) scalar030_06)

theorem coefficient_0223_0470 :
    rowColumnCheck integerGrams directData pair0223 470 = true :=
  row_decoded_column integerGrams directData pair0223 pair0470 470 pair_query0470.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair0470 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0223 pair0470 3 28 7 29 0 0 0 0 0 pair_query0223.permutations pair_query0470.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0223 pair0470 223 470 230 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0223 pair_query0470 holo_map230 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    29 28 4 1 3 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 29 7 28 226 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0230 ordered_query0497 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 29 3 226 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1883 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 7 3 4 1 25 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) )) scalar065_10)

theorem coefficient_0223_0526 :
    rowColumnCheck integerGrams directData pair0223 526 = true :=
  row_decoded_column integerGrams directData pair0223 pair0526 526 pair_query0526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair0526 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0223
    pair0526 3 28 8 26 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0223.permutations pair_query0526.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0223 pair0526 223 526 230 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0223 pair_query0526 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 26 28 196 2 1 3 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0209 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 8 28 34 1 3 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0227 ordered_query0564 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 26 3 34 1 15 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1884
    ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 8 3 196 2 12 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1902 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0223_0583 :
    rowColumnCheck integerGrams directData pair0223 583 = true :=
  row_decoded_column integerGrams directData pair0223 pair0583 583 pair_query0583.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair0583 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0223 pair0583 3 28 9 25 0 0 0 0 0 pair_query0223.permutations pair_query0583.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0223 pair0583 223 583 230 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0223 pair_query0583 holo_map230 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9
    25 28 204 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0210 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 25 9 28 42 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query0631 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 9 25 3 42 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1885 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 9 3 204 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_0223_0639 :
    rowColumnCheck integerGrams directData pair0223 639 = true :=
  row_decoded_column integerGrams directData pair0223 pair0639 639 pair_query0639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair0639 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0223 pair0639 3 28 10 24 0 0 0 0 0 pair_query0223.permutations pair_query0639.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0223 pair0639 223 639 230 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0223 pair_query0639 holo_map230 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10
    24 28 76 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 24 10 28 170 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query0698 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 10 24 3 170 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1886 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 10 3 76 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0673 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_0223_0694 :
    rowColumnCheck integerGrams directData pair0223 694 = true :=
  row_decoded_column integerGrams directData pair0223 pair0694 694 pair_query0694.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair0694 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0223
    pair0694 3 28 11 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0223.permutations pair_query0694.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0223 pair0694 223 694 230 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0223 pair_query0694 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 23 28 68 1 3 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0212 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 11 28 162 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0224 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 11 23 3 162 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1887 ordered_query1544 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 11 3 68 1 15 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1899 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) )) scalar030_03)

theorem coefficient_0223_0912 :
    rowColumnCheck integerGrams directData pair0223 912 = true :=
  row_decoded_column integerGrams directData pair0223 pair0912 912 pair_query0912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair0912 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0223 pair0912 3 28 15 27 0 0 0 0 0 pair_query0223.permutations pair_query0912.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0223 pair0912 223 912 230 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0223 pair_query0912 holo_map230 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15
    27 28 64 1 3 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0216 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 27 15 28 166 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 27 3 166 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1891 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 15 3 64 1 25 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1903 ordered_query1008 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) )) scalar065_10)

theorem coefficient_0223_1118 :
    rowColumnCheck integerGrams directData pair0223 1118 = true :=
  row_decoded_column integerGrams directData pair0223 pair1118 1118 pair_query1118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair1118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0223 pair1118 3 28 19 35 0 0 0 0 0 pair_query0223.permutations pair_query1118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0223 pair1118 223 1118 230 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0223 pair_query1118 holo_map230 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 35 28 2 1 3 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 35 19 28 228 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0236 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 35 3 228 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1895 ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 19 3 2 1 25 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1911 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) )) scalar065_10)

theorem coefficient_0223_1209 :
    rowColumnCheck integerGrams directData pair0223 1209 = true :=
  row_decoded_column integerGrams directData pair0223 pair1209 1209 pair_query1209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0223 pair1209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0223 pair1209 3 28 21 33 0 0 0 0 0 pair_query0223.permutations pair_query1209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0223 pair1209 223 1209 230 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0223 pair_query1209 holo_map230 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    21 33 28 198 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0222 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 21 28 32 1 3 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 33 3 32 1 25 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 21 3 198 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1909 ordered_query1410 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0224_0224 :
    rowColumnCheck integerGrams directData pair0224 224 = true :=
  row_decoded_column integerGrams directData pair0224 pair0224 224 pair_query0224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair0224 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0224 pair0224 3 29 3 29 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0224.permutations
    pair_query0224.permutations (row_hnum_of_cached_queries integerGrams directData pair0224 pair0224 224 224 226 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0224
    pair_query0224 holo_map226 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 29 29 0 0 3 29 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0204 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 29 3 29 226 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0230 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 29 3 226 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1946 ordered_query1946 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    29 3 3 0 0 29 3 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1972 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1946 (by decide +kernel) )) scalar030_06)

theorem coefficient_0224_0469 :
    rowColumnCheck integerGrams directData pair0224 469 = true :=
  row_decoded_column integerGrams directData pair0224 pair0469 469 pair_query0469.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair0469 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0224 pair0469 3 29 7 28 0 0 0 0 0 pair_query0224.permutations pair_query0469.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0224 pair0469 224 469 226 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0224 pair_query0469 holo_map226 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7
    28 29 4 1 3 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0208 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 28 7 29 230 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0229 ordered_query0498 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 28 3 230 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1950 ordered_query1879 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 7 3 4 1 35 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query0472 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0224_0698 :
    rowColumnCheck integerGrams directData pair0224 698 = true :=
  row_decoded_column integerGrams directData pair0224 pair0698 698 pair_query0698.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair0698 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0224 pair0698 3 29 11 27 0 0 0 0 0 pair_query0224.permutations pair_query0698.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0224 pair0698 224 698 226 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0224 pair_query0698 holo_map226 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11
    27 29 68 1 3 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0212 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0145 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 27 11 29 166 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0228 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 27 3 166 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1954 ordered_query1812 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 11 3 68 1 35 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1970 ordered_query0740 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1413 (by decide +kernel) )) scalar065_10)

theorem coefficient_0224_0752 :
    rowColumnCheck integerGrams directData pair0224 752 = true :=
  row_decoded_column integerGrams directData pair0224 pair0752 752 pair_query0752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair0752 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0224
    pair0752 3 29 12 26 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0224.permutations pair_query0752.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0224 pair0752 224 752 226 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0224 pair_query0752 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 26 29 192 2 1 3 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0213 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 26 12 29 34 1 3 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0227 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 26 3 34 1 16 13 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1955
    ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 12 3 192 2 12 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0224_0805 :
    rowColumnCheck integerGrams directData pair0224 805 = true :=
  row_decoded_column integerGrams directData pair0224 pair0805 805 pair_query0805.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair0805 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0224 pair0805 3 29 13 25 0 0 0 0 0 pair_query0224.permutations pair_query0805.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0224 pair0805 224 805 226 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0224 pair_query0805 holo_map226 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13
    25 29 200 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0214 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 25 13 29 42 2 9 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query0900 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 13 25 3 42 2 13 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1956 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 13 3 200 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0874
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_0224_0857 :
    rowColumnCheck integerGrams directData pair0224 857 = true :=
  row_decoded_column integerGrams directData pair0224 pair0857 857 pair_query0857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair0857 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0224 pair0857 3 29 14 24 0 0 0 0 0 pair_query0224.permutations pair_query0857.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0224 pair0857 224 857 226 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0224 pair_query0857 holo_map226 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 14
    24 29 72 2 9 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 24 14 29 170 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0225 ordered_query0967 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 14 24 3 170 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1957 ordered_query1611 mixed_map170 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 14 3 72 2 12 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1967 ordered_query0941 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_0224_0908 :
    rowColumnCheck integerGrams directData pair0224 908 = true :=
  row_decoded_column integerGrams directData pair0224 pair0908 908 pair_query0908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair0908 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0224
    pair0908 3 29 15 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0224.permutations pair_query0908.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0224 pair0908 224 908 226 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0224 pair_query0908 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 23 29 64 1 3 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0216 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 15 29 162 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0224 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 29 15 23 3 162 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1958 ordered_query1544 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 15 3 64 1 15 13 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1966 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0613 (by decide +kernel) )) scalar030_03)

theorem coefficient_0224_1119 :
    rowColumnCheck integerGrams directData pair0224 1119 = true :=
  row_decoded_column integerGrams directData pair0224 pair1119 1119 pair_query1119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair1119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0224 pair1119 3 29 19 36 0 0 0 0 0 pair_query0224.permutations pair_query1119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0224 pair1119 224 1119 226 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0224 pair_query1119 holo_map226 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    19 36 29 2 1 3 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0220 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 36 19 29 224 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0237 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 36 3 224 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1962 ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 19 3 2 1 26 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1979 ordered_query1276
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) )) scalar065_10)

theorem coefficient_0224_1254 :
    rowColumnCheck integerGrams directData pair0224 1254 = true :=
  row_decoded_column integerGrams directData pair0224 pair1254 1254 pair_query1254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0224 pair1254 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0224 pair1254 3 29 22 33 0 0 0 0 0 pair_query0224.permutations pair_query1254.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0224 pair1254 224 1254 226 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0224 pair_query1254 holo_map226 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    22 33 29 194 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0223 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 33 22 29 32 1 3 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0234 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 33 3 32 1 26 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query2214
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 22 3 194 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1976 ordered_query1477 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0225_0033 :
    rowColumnCheck integerGrams directData pair0225 33 = true :=
  row_decoded_column integerGrams directData pair0225 pair0033 33 pair_query0033.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair0033 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0225 pair0033 3 30 0 33 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0225.permutations
    pair_query0033.permutations (row_hnum_of_cached_queries integerGrams directData pair0225 pair0033 225 33 160 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0225
    pair_query0033 holo_map160 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 0 33 30 128 1 10 16 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0201 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    33 0 30 32 1 3 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0234 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 33 3 32 1 10 13 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0413 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 33 0 3 128 1 6 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2043 ordered_query0003 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0240 (by decide +kernel) )) scalar030_05)

theorem coefficient_0225_0098 :
    rowColumnCheck integerGrams directData pair0225 98 = true :=
  row_decoded_column integerGrams directData pair0225 pair0098 98 pair_query0098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair0098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0225 pair0098 3 30 1 32 0 0 0 0 0 pair_query0225.permutations pair_query0098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0225 pair0098 225 98 160 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0225 pair_query0098 holo_map160 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 1
    32 30 136 1 30 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0202 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1216 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 32 1 30 40 2 9 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0233 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 32 3 40 2 10 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2011 ordered_query2147
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 1 3 136 1 6 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2042 ordered_query0070 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0225_0162 :
    rowColumnCheck integerGrams directData pair0225 162 = true :=
  row_decoded_column integerGrams directData pair0225 pair0162 162 pair_query0162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair0162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0225 pair0162 3 30 2 31 0 0 0 0 0 pair_query0225.permutations pair_query0162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0225 pair0162 225 162 160 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0225 pair_query0162 holo_map160 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 2
    31 30 8 1 30 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0203 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1216 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 3 31 2 30 168 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0232 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 31 3 168 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2012 ordered_query2080 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 2 3 8 1 6 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041
    ordered_query0137 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0225_0225 :
    rowColumnCheck integerGrams directData pair0225 225 = true :=
  row_decoded_column integerGrams directData pair0225 pair0225 225 pair_query0225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair0225 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0225
    pair0225 3 30 3 30 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0225.permutations pair_query0225.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0225 pair0225 225 225 160 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0225 pair_query0225 holo_map160 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 3 30 30 0 0 3 30 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0204
    ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 3 30 160 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0231 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 30 3 160 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2013
    ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 3 3 0 0 30 3 67 1
    1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2040 ordered_query0204 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2013 (by decide +kernel) )) scalar030_07)

theorem coefficient_0225_0475 :
    rowColumnCheck integerGrams directData pair0225 475 = true :=
  row_decoded_column integerGrams directData pair0225 pair0475 475 pair_query0475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair0475 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0225 pair0475 3 30 7 34 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0225.permutations
    pair_query0475.permutations (row_hnum_of_cached_queries integerGrams directData pair0225 pair0475 225 475 160 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0225
    pair_query0475 holo_map160 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 7 34 30 4 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0208 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    34 7 30 164 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0235 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 34 3 164 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2017
    ordered_query2281 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 7 3 4 1 6 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0253
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0225_0706 :
    rowColumnCheck integerGrams directData pair0225 706 = true :=
  row_decoded_column integerGrams directData pair0225 pair0706 706 pair_query0706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair0706 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0225 pair0706 3 30 11 35 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0225.permutations
    pair_query0706.permutations (row_hnum_of_cached_queries integerGrams directData pair0225 pair0706 225 706 160 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0225
    pair_query0706 holo_map160 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 11 35 30 68 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0212 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    35 11 30 228 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0236 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11 35 3 228 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2021
    ordered_query2348 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 11 3 68 1 6 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0253
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0225_0921 :
    rowColumnCheck integerGrams directData pair0225 921 = true :=
  row_decoded_column integerGrams directData pair0225 pair0921 921 pair_query0921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair0921 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0225 pair0921 3 30 15 36 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0225.permutations
    pair_query0921.permutations (row_hnum_of_cached_queries integerGrams directData pair0225 pair0921 225 921 160 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0225
    pair_query0921 holo_map160 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 15 36 30 64 1 3 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0216 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    36 15 30 224 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0237 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15 36 3 224 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2025
    ordered_query2415 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 15 3 64 1 6 13 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2046 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0253
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0225_0962 :
    rowColumnCheck integerGrams directData pair0225 962 = true :=
  row_decoded_column integerGrams directData pair0225 pair0962 962 pair_query0962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair0962 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0225 pair0962 3 30 16 26 0 0 0 0 0 pair_query0225.permutations pair_query0962.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0225 pair0962 225 962 160 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0225 pair_query0962 holo_map160 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    16 26 30 130 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0217 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 16 30 34 1 3 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0227 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 26 3 34 1 30 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2026 ordered_query1745
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 16 3 130 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2036 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0225_1011 :
    rowColumnCheck integerGrams directData pair0225 1011 = true :=
  row_decoded_column integerGrams directData pair0225 pair1011 1011 pair_query1011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0225 pair1011 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0225 pair1011 3 30 17 25 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0225.permutations
    pair_query1011.permutations (row_hnum_of_cached_queries integerGrams directData pair0225 pair1011 225 1011 160 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0225
    pair_query1011 holo_map160 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17 25 30 138 2 9 21 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0218 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3
    25 17 30 42 2 9 21 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0226 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 17 25 3 42 2 24 18 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2027
    ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 25 17 3 138 2 24 18 28 1 (-1)
    36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2035 ordered_query1142 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690
    (by decide +kernel) )) scalar056_12)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
