/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch001.coefficient_0627_0135
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0627_0135 :
    rowColumnCheck integerGrams directData pair0627 135 = true :=
  row_decoded_column integerGrams directData pair0627 pair0135 135 pair_query0135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair0135 10 12 2 4 0 0 0 0 0 pair_query0627.permutations pair_query0135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair0135 627 135 140 2 11 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0135 holo_map140 holo_dim2 holo_nums2 entry_holo2_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2
    4 12 68 1 12 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query0280 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0500 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 4 2 12 200 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query0146 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 2 4 10 200 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0806 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 4 2 10 68 1 30 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0808 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1202 (by decide +kernel) )) scalar065_10)

theorem coefficient_0627_0200 :
    rowColumnCheck integerGrams directData pair0627 200 = true :=
  row_decoded_column integerGrams directData pair0627 pair0200 200 pair_query0200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0200 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0627 pair0200 10 12 3 5 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query0627.permutations
    pair_query0200.permutations (row_hnum_of_cached_queries integerGrams directData pair0627 pair0200 627 200 140 2 11 9 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0627
    pair_query0200 holo_map140 holo_dim2 holo_nums2 entry_holo2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 5 12 76 2 18 21 28 1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query0673 ordered_query0347 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    5 3 12 192 2 22 1 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0675 ordered_query0213 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 3 5 10 192 2 10 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0807
    ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 5 3 10 76 2 24 9 28 (-1) 1
    34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0809 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0681
    (by decide +kernel) )) scalar056_03)

theorem coefficient_0627_0514 :
    rowColumnCheck integerGrams directData pair0627 514 = true :=
  row_decoded_column integerGrams directData pair0627 pair0514 514 pair_query0514.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0514 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0627 pair0514 10 12 8 14 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query0627.permutations
    pair_query0514.permutations (row_hnum_of_cached_queries integerGrams directData pair0627 pair0514 627 514 140 2 11 10 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0627
    pair_query0514 holo_map140 holo_dim2 holo_nums2 entry_holo2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 14 12 136 1 12 13 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query0950 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 8 12 4 1 22 20 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0684 ordered_query0548 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0900 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 8 14 10 4 1 30 32 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0812
    ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 14 8 10 136 1 3 2 40 1 1
    57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0818 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0122
    (by decide +kernel) )) scalar056_09)

theorem coefficient_0627_0573 :
    rowColumnCheck integerGrams directData pair0627 573 = true :=
  row_decoded_column integerGrams directData pair0627 pair0573 573 pair_query0573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0573 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair0573 10 12 9 15 0 0 0 0 0 pair_query0627.permutations pair_query0573.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair0573 627 573 140 2 11 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0573 holo_map140 holo_dim2 holo_nums2 entry_holo2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 9 15 12 128 1 22 13 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query1017 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 15 9 12 12 2 22 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0615 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 9 15 10 12 2 24 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0813 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 15 9 10 128 1 3 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0819 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) )) scalar065_10)

theorem coefficient_0627_0627 :
    rowColumnCheck integerGrams directData pair0627 627 = true :=
  row_decoded_column integerGrams directData pair0627 pair0627 627 pair_query0627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0627 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0627 pair0627 10 12 10 12 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query0627.permutations
    pair_query0627.permutations (row_hnum_of_cached_queries integerGrams directData pair0627 pair0627 627 627 140 2 11 11 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0627
    pair_query0627 holo_map140 holo_dim2 holo_nums2 entry_holo2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 12 12 0 0 10 12 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0680 ordered_query0816 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0682 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 12 10 12 140 2 21 21 28 1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query0682 ordered_query0682 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0609 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 10 12 10 140 2 24 24 28 1 1 63739462047788371925818057320 63739462047788371925818057320
    IntegerQuarticData.mixed2 ordered_query0814 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0696 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12
    12 10 10 0 0 12 10 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0816 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0814 (by decide +kernel) )) scalar056_14)

theorem coefficient_0627_0684 :
    rowColumnCheck integerGrams directData pair0627 684 = true :=
  row_decoded_column integerGrams directData pair0627 pair0684 684 pair_query0684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0684 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair0684 10 12 11 13 0 0 0 0 0 pair_query0627.permutations pair_query0684.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair0684 627 684 140 2 11 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0684 holo_map140 holo_dim2 holo_nums2 entry_holo2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 11 13 12 8 1 22 13 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query0883 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0893 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 13 11 12 132 2 22 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0749 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0637 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 11 13 10 132 2 24 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0815 ordered_query0881 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0699 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 13 11 10 8 1 3 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0817
    ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0152 (by decide +kernel) )) scalar065_10)

theorem coefficient_0627_1055 :
    rowColumnCheck integerGrams directData pair0627 1055 = true :=
  row_decoded_column integerGrams directData pair0627 pair1055 1055 pair_query1055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair1055 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair1055 10 12 18 20 0 0 0 0 0 pair_query0627.permutations pair_query1055.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair1055 627 1055 140 2 11 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query1055 holo_map140 holo_dim2 holo_nums2 entry_holo2_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    18 20 12 70 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0688 ordered_query1352 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 20 18 12 202 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0690 ordered_query1218 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 18 20 10 202 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0822 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 20 18 10 70 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0824 ordered_query1216 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0627_1377 :
    rowColumnCheck integerGrams directData pair0627 1377 = true :=
  row_decoded_column integerGrams directData pair0627 pair1377 1377 pair_query1377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair1377 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair1377 10 12 25 27 0 0 0 0 0 pair_query0627.permutations pair_query1377.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair1377 627 1377 140 2 11 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query1377 holo_map140 holo_dim2 holo_nums2 entry_holo2_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    25 27 12 102 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0695 ordered_query1821 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 27 25 12 234 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0697 ordered_query1687 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 25 27 10 234 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0829 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 27 25 10 102 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0831 ordered_query1685
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0627_1650 :
    rowColumnCheck integerGrams directData pair0627 1650 = true :=
  row_decoded_column integerGrams directData pair0627 pair1650 1650 pair_query1650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair1650 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair1650 10 12 32 34 0 0 0 0 0 pair_query0627.permutations pair_query1650.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair1650 627 1650 140 2 11 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query1650 holo_map140 holo_dim2 holo_nums2 entry_holo2_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    32 34 12 100 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0702 ordered_query2290 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 10 34 32 12 232 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0704 ordered_query2156 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 32 34 10 232 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0836 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 34 32 10 100 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0838 ordered_query2154
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0627_1874 :
    rowColumnCheck integerGrams directData pair0627 1874 = true :=
  row_decoded_column integerGrams directData pair0627 pair1874 1874 pair_query1874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair1874 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair1874 10 12 39 41 0 0 0 0 0 pair_query0627.permutations pair_query1874.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair1874 627 1874 140 2 11 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query1874 holo_map140 holo_dim2 holo_nums2 entry_holo2_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    39 41 12 69 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0709 ordered_query2759 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 41 39 12 201 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0711 ordered_query2625 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 39 41 10 201 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0843 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 41 39 10 69 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0845 ordered_query2623 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0627_2109 :
    rowColumnCheck integerGrams directData pair0627 2109 = true :=
  row_decoded_column integerGrams directData pair0627 pair2109 2109 pair_query2109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair2109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair2109 10 12 49 51 0 0 0 0 0 pair_query0627.permutations pair_query2109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair2109 627 2109 140 2 11 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query2109 holo_map140 holo_dim2 holo_nums2 entry_holo2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    49 51 12 85 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0719 ordered_query3429 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 51 49 12 217 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0721 ordered_query3295 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 49 51 10 217 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0853 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 51 49 10 85 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0855 ordered_query3293 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0627_2244 :
    rowColumnCheck integerGrams directData pair0627 2244 = true :=
  row_decoded_column integerGrams directData pair0627 pair2244 2244 pair_query2244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair2244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0627 pair2244 10 12 59 61 0 0 0 0 0 pair_query0627.permutations pair_query2244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0627 pair2244 627 2244 140 2 11 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0627 pair_query2244 holo_map140 holo_dim2 holo_nums2 entry_holo2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    59 61 12 84 2 3 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0729 ordered_query4099 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0102 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 61 59 12 216 3 5 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0731 ordered_query3965 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 59 61 10 216 3 1 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0863 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 12 61 59 10 84 2 9 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0865 ordered_query3963
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0264 (by decide +kernel) )) scalar065_10)

theorem coefficient_0628_0007 :
    rowColumnCheck integerGrams directData pair0628 7 = true :=
  row_decoded_column integerGrams directData pair0628 pair0007 7 pair_query0007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0007 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0628 pair0007 10 13 0 7 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query0628.permutations
    pair_query0007.permutations (row_hnum_of_cached_queries integerGrams directData pair0628 pair0007 628 7 132 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query0628
    pair_query0007 holo_map132 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 7 13 204 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query0482 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    7 0 13 72 2 22 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0677 ordered_query0013 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0616 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 0 7 10 72 2 17 27 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0871
    ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 7 0 10 204 2 26 0 28 1 1
    (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query0878 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0728
    (by decide +kernel) )) scalar056_10)

theorem coefficient_0628_0072 :
    rowColumnCheck integerGrams directData pair0628 72 = true :=
  row_decoded_column integerGrams directData pair0628 pair0072 72 pair_query0072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0072 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628 pair0072 10 13 1 6 0 0 0 0 0 pair_query0628.permutations pair_query0072.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0628 pair0072 628 72 132 2 12 9 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0072 holo_map132 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 1 6 13 196 2 18 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query0415 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 6 1 13 64 1 22 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query0080 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0881 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 1 6 10 64 1 11 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0872 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 6 1 10 196 2 27 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0877 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_0628_0136 :
    rowColumnCheck integerGrams directData pair0628 136 = true :=
  row_decoded_column integerGrams directData pair0628 pair0136 136 pair_query0136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0136 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628 pair0136 10 13 2 5 0 0 0 0 0 pair_query0628.permutations pair_query0136.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0628 pair0136 628 136 132 2 12 8 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0136 holo_map132 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 2 5 13 68 1 12 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query0348 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0501 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 5 2 13 192 2 22 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0675 ordered_query0147 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 2 5 10 192 2 19 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0873 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 5 2 10 68 1 31 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0876 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1242 (by decide +kernel) )) scalar065_10)

theorem coefficient_0628_0199 :
    rowColumnCheck integerGrams directData pair0628 199 = true :=
  row_decoded_column integerGrams directData pair0628 pair0199 199 pair_query0199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0199 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628
    pair0199 10 13 3 4 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0628.permutations pair_query0199.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0628 pair0199 628 199 132 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0199 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 4 13 76 2 18 20 28 1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0673 ordered_query0281 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 3 13 200 2 21 9 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0674 ordered_query0214 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0597
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 3 4 10 200 2 18 24 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0874 ordered_query0278
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 4 3 10 76 2 25 9 28 (-1) 1 (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0875 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_00)

theorem coefficient_0628_0515 :
    rowColumnCheck integerGrams directData pair0628 515 = true :=
  row_decoded_column integerGrams directData pair0628 pair0515 515 pair_query0515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0515 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628 pair0515 10 13 8 15 0 0 0 0 0 pair_query0628.permutations pair_query0515.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0628 pair0515 628 515 132 2 12 10 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0515 holo_map132 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 8 15 13 136 1 12 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query1018 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0513 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 15 8 13 12 2 22 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0549 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 8 15 10 12 2 25 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0879 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 15 8 10 136 1 23 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0886 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0922 (by decide +kernel) )) scalar065_10)

theorem coefficient_0628_0572 :
    rowColumnCheck integerGrams directData pair0628 572 = true :=
  row_decoded_column integerGrams directData pair0628 pair0572 572 pair_query0572.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0572 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0628 pair0572 10 13 9 14 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0628.permutations
    pair_query0572.permutations (row_hnum_of_cached_queries integerGrams directData pair0628 pair0572 628 572 132 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query0628 pair_query0572 holo_map132 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 14 13 128 1 22 23 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0679 ordered_query0951 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0903 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 14 9 13 4 1 22 21 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0684 ordered_query0616 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0901 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 9 14 10 4 1 31 32 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0880 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1272 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 13 14 9 10 128 1 33 32 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0885 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1352 (by decide +kernel) )) scalar056_11)

theorem coefficient_0628_0628 :
    rowColumnCheck integerGrams directData pair0628 628 = true :=
  row_decoded_column integerGrams directData pair0628 pair0628 628 pair_query0628.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0628 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628
    pair0628 10 13 10 13 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0628.permutations pair_query0628.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0628 pair0628 628 628 132 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0628 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 13 13 0 0 10 13 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query0884 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13
    10 13 132 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0683 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 10 13 10 132 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0881
    ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 13 10 10 0 0 13 10 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0884 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0881 (by decide +kernel) )) scalar056_15)

theorem coefficient_0628_0683 :
    rowColumnCheck integerGrams directData pair0628 683 = true :=
  row_decoded_column integerGrams directData pair0628 pair0683 683 pair_query0683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0683 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628 pair0683 10 13 11 12 0 0 0 0 0 pair_query0628.permutations pair_query0683.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0628 pair0683 628 683 132 2 12 11 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0683 holo_map132 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 11 12 13 8 1 22 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query0817 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0883 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 12 11 13 140 2 21 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query0750 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 11 12 10 140 2 26 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0882 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0752 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 12 11 10 8 1 13 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0883
    ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0552 (by decide +kernel) )) scalar065_10)

theorem coefficient_0628_1103 :
    rowColumnCheck integerGrams directData pair0628 1103 = true :=
  row_decoded_column integerGrams directData pair0628 pair1103 1103 pair_query1103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair1103 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628
    pair1103 10 13 19 20 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0628.permutations pair_query1103.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0628 pair1103 628 1103 132 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query1103 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 20 13 78 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0689 ordered_query1353 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20 19 13 202 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0690 ordered_query1286 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 19 20 10 202 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0890 ordered_query1350
    mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 20 19 10 78 3 6 10 18 (-1) 1 (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0891 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0628_1418 :
    rowColumnCheck integerGrams directData pair0628 1418 = true :=
  row_decoded_column integerGrams directData pair0628 pair1418 1418 pair_query1418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair1418 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628
    pair1418 10 13 26 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0628.permutations pair_query1418.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0628 pair1418 628 1418 132 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query1418 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 26 27 13 110 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0696 ordered_query1822 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 27 26 13 234 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0697 ordered_query1755 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 26 27 10 234 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0897 ordered_query1819
    mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 27 26 10 110 3 6 10 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0898 ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0628_1684 :
    rowColumnCheck integerGrams directData pair0628 1684 = true :=
  row_decoded_column integerGrams directData pair0628 pair1684 1684 pair_query1684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair1684 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628
    pair1684 10 13 33 34 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0628.permutations pair_query1684.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0628 pair1684 628 1684 132 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query1684 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 33 34 13 108 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0703 ordered_query2291 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 34 33 13 232 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0704 ordered_query2224 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 33 34 10 232 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0904 ordered_query2288
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 34 33 10 108 3 6 10 18 (-1) 1
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0905 ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0628_1901 :
    rowColumnCheck integerGrams directData pair0628 1901 = true :=
  row_decoded_column integerGrams directData pair0628 pair1901 1901 pair_query1901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair1901 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628
    pair1901 10 13 40 41 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0628.permutations pair_query1901.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0628 pair1901 628 1901 132 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query1901 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 41 13 77 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0710 ordered_query2760 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41 40 13 201 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0711 ordered_query2693 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 40 41 10 201 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0911 ordered_query2757
    mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 41 40 10 77 3 6 10 18 (-1) 1 (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0912 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0628_2126 :
    rowColumnCheck integerGrams directData pair0628 2126 = true :=
  row_decoded_column integerGrams directData pair0628 pair2126 2126 pair_query2126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair2126 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628
    pair2126 10 13 50 51 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0628.permutations pair_query2126.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0628 pair2126 628 2126 132 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query2126 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 50 51 13 93 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0720 ordered_query3430 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 51 50 13 217 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0721 ordered_query3363 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 50 51 10 217 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0921 ordered_query3427
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 51 50 10 93 3 6 10 18 (-1) 1 (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0922 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0628_2251 :
    rowColumnCheck integerGrams directData pair0628 2251 = true :=
  row_decoded_column integerGrams directData pair0628 pair2251 2251 pair_query2251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair2251 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0628
    pair2251 10 13 60 61 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0628.permutations pair_query2251.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0628 pair2251 628 2251 132 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0628 pair_query2251 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 60 61 13 92 3 3 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0730 ordered_query4100 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 61 60 13 216 3 5 10 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0731 ordered_query4033 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0100
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 60 61 10 216 3 3 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0931 ordered_query4097
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 13 61 60 10 92 3 6 10 18 (-1) 1 (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0932 ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_0629_0004 :
    rowColumnCheck integerGrams directData pair0629 4 = true :=
  row_decoded_column integerGrams directData pair0629 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair0004 10 14 0 4 0 0 0 0 0 pair_query0629.permutations pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair0004 629 4 4 1 12 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 4 14
    204 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0670 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 4 0 14 200 2 21 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0588
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 4 10 200 2 17 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0938 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 0 10 204 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query0010 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_0071 :
    rowColumnCheck integerGrams directData pair0629 71 = true :=
  row_decoded_column integerGrams directData pair0629 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0071 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair0071 10 14 1 5 0 0 0 0 0 pair_query0629.permutations pair_query0071.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair0071 629 71 4 1 12 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query0071 holo_map004 holo_dim1 holo_nums1 entry_holo1_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 5
    14 196 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 5 1 14 192 2 22 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0675 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 5 10 192 2 18 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 1 10 196 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0943 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_0137 :
    rowColumnCheck integerGrams directData pair0629 137 = true :=
  row_decoded_column integerGrams directData pair0629 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0137 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair0137 10 14 2 6 0 0 0 0 0 pair_query0629.permutations pair_query0137.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair0137 629 137 4 1 12 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query0137 holo_map004 holo_dim1 holo_nums1 entry_holo1_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 6
    14 68 1 12 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0502 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 6 2 14 64 1 22 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0882 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 6 10 64 1 12 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 2 10 68 1 32 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1282 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_0202 :
    rowColumnCheck integerGrams directData pair0629 202 = true :=
  row_decoded_column integerGrams directData pair0629 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair0202 10 14 3 7 0 0 0 0 0 pair_query0629.permutations pair_query0202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair0202 629 202 4 1 12 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query0202 holo_map004 holo_dim1 holo_nums1 entry_holo1_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 7
    14 76 2 18 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 7 3 14 72 2 22 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0677 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 7 10 72 2 18 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 3 10 76 2 26 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0945 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_0512 :
    rowColumnCheck integerGrams directData pair0629 512 = true :=
  row_decoded_column integerGrams directData pair0629 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0512 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair0512 10 14 8 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0629.permutations
    pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair0512 629 512 4 1 12 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 12 14 136 1 12 3 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 8 14 140 2 21 20 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0682 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 12 10 140 2 25 24 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0946
    ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 8 10 136 1 13 2 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0950 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0522
    (by decide +kernel) )) scalar065_11)

theorem coefficient_0629_0571 :
    rowColumnCheck integerGrams directData pair0629 571 = true :=
  row_decoded_column integerGrams directData pair0629 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0571 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair0571 10 14 9 13 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0629.permutations
    pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair0571 629 571 4 1 12 11 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 13 14 128 1 22 33 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0679 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0913 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    13 9 14 132 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0683 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 13 10 132 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query0947 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    13 9 10 128 1 23 32 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0951 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0952 (by decide +kernel) )) scalar065_13)

theorem coefficient_0629_0629 :
    rowColumnCheck integerGrams directData pair0629 629 = true :=
  row_decoded_column integerGrams directData pair0629 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0629 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629
    pair0629 10 14 10 14 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0629.permutations pair_query0629.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0629 pair0629 629 629 4 1 12 12 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query0629 holo_map004 holo_dim1
    holo_nums1 entry_holo1_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 14 14 0 0 10 14 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 10 14 4 1 22 22 40
    1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0684 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0902
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 14 10 4 1 32 32 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0948 ordered_query0948
    mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 10 10 0 0 14 10 67 1 1 21570821950889853441101492190
    21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0952 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0948 (by decide +kernel) ))
    scalar065_14)

theorem coefficient_0629_0686 :
    rowColumnCheck integerGrams directData pair0629 686 = true :=
  row_decoded_column integerGrams directData pair0629 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0686 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair0686 10 14 11 15 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0629.permutations
    pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair0686 629 686 4 1 12 13 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0253 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 15 14 8 1 22 33 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0681 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0913 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    15 11 14 12 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0685 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 15 10 12 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0949
    ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 11 10 8 1 23 32 40 1 1
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query0953 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0952
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0629_0956 :
    rowColumnCheck integerGrams directData pair0629 956 = true :=
  row_decoded_column integerGrams directData pair0629 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair0956 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair0956 10 14 16 20 0 0 0 0 0 pair_query0629.permutations pair_query0956.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair0956 629 956 4 1 12 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query0956 holo_map004 holo_dim1 holo_nums1 entry_holo1_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 16
    20 14 206 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 20 16 14 202 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0690 ordered_query1086 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 16 20 10 202 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0954 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 16 10 206 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0958 ordered_query1082 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_1198 :
    rowColumnCheck integerGrams directData pair0629 1198 = true :=
  row_decoded_column integerGrams directData pair0629 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair1198 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair1198 10 14 21 22 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0629.permutations
    pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair1198 629 1198 4 1 12 14 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 22 14 138 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0691 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    22 21 14 142 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0692 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 22 10 142 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0959
    ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 21 10 138 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0960 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0629_1292 :
    rowColumnCheck integerGrams directData pair0629 1292 = true :=
  row_decoded_column integerGrams directData pair0629 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair1292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair1292 10 14 23 27 0 0 0 0 0 pair_query0629.permutations pair_query1292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair1292 629 1292 4 1 12 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query1292 holo_map004 holo_dim1 holo_nums1 entry_holo1_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 23
    27 14 238 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 27 23 14 234 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0697 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 23 27 10 234 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 27 23 10 238 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0965 ordered_query1551 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_1499 :
    rowColumnCheck integerGrams directData pair0629 1499 = true :=
  row_decoded_column integerGrams directData pair0629 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair1499 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair1499 10 14 28 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0629.permutations
    pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair1499 629 1499 4 1 12 15 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 29 14 170 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0698 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    29 28 14 174 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0699 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 28 29 10 174 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0966
    ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 28 10 170 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0967 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0629_1579 :
    rowColumnCheck integerGrams directData pair0629 1579 = true :=
  row_decoded_column integerGrams directData pair0629 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair1579 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair1579 10 14 30 34 0 0 0 0 0 pair_query0629.permutations pair_query1579.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair1579 629 1579 4 1 12 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query1579 holo_map004 holo_dim1 holo_nums1 entry_holo1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 30
    34 14 236 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 34 30 14 232 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0704 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 30 34 10 232 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 34 30 10 236 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0972 ordered_query2020 mixed_map236
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_1751 :
    rowColumnCheck integerGrams directData pair0629 1751 = true :=
  row_decoded_column integerGrams directData pair0629 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair1751 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair1751 10 14 35 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0629.permutations
    pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair1751 629 1751 4 1 12 16 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 36 14 168 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0705 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 36 35 14 172 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0706 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 36 10 172 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query0973 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    36 35 10 168 2 4 12 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0974 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0124 (by decide +kernel) )) scalar065_12)

theorem coefficient_0629_1817 :
    rowColumnCheck integerGrams directData pair0629 1817 = true :=
  row_decoded_column integerGrams directData pair0629 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair1817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair1817 10 14 37 41 0 0 0 0 0 pair_query0629.permutations pair_query1817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair1817 629 1817 4 1 12 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query1817 holo_map004 holo_dim1 holo_nums1 entry_holo1_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 37
    41 14 205 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 41 37 14 201 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0711 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 37 41 10 201 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0975 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 41 37 10 205 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0979 ordered_query2489 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_1954 :
    rowColumnCheck integerGrams directData pair0629 1954 = true :=
  row_decoded_column integerGrams directData pair0629 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair1954 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair1954 10 14 42 43 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0629.permutations
    pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair1954 629 1954 4 1 12 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 43 14 137 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0712 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    43 42 14 141 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0713 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 43 10 141 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0980
    ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 42 10 137 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0981 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0629_2072 :
    rowColumnCheck integerGrams directData pair0629 2072 = true :=
  row_decoded_column integerGrams directData pair0629 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair2072 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair2072 10 14 47 51 0 0 0 0 0 pair_query0629.permutations pair_query2072.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair2072 629 2072 4 1 12 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query2072 holo_map004 holo_dim1 holo_nums1 entry_holo1_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 47
    51 14 221 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 51 47 14 217 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0721 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 47 51 10 217 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0985 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 51 47 10 221 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0989 ordered_query3159 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_2159 :
    rowColumnCheck integerGrams directData pair0629 2159 = true :=
  row_decoded_column integerGrams directData pair0629 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair2159 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair2159 10 14 52 53 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0629.permutations
    pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair2159 629 2159 4 1 12 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 53 14 153 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0722 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    53 52 14 157 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0723 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 53 10 157 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0990
    ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 52 10 153 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query0991 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0629_2227 :
    rowColumnCheck integerGrams directData pair0629 2227 = true :=
  row_decoded_column integerGrams directData pair0629 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair2227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0629 pair2227 10 14 57 61 0 0 0 0 0 pair_query0629.permutations pair_query2227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0629 pair2227 629 2227 4 1 12 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0629 pair_query2227 holo_map004 holo_dim1 holo_nums1 entry_holo1_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 57
    61 14 220 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query4101 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 61 57 14 216 3 5 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0731 ordered_query3833 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 57 61 10 216 3 2 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0995 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 61 57 10 220 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0999 ordered_query3829 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_0629_2264 :
    rowColumnCheck integerGrams directData pair0629 2264 = true :=
  row_decoded_column integerGrams directData pair0629 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0629 pair2264 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0629 pair2264 10 14 62 63 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0629.permutations
    pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData pair0629 pair2264 629 2264 4 1 12 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0629
    pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 63 14 152 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0732 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 63 62 14 156 3 5 12 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0733 ordered_query4168 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 62 63 10 156 3 6 13 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query1000 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    63 62 10 152 2 4 12 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1001 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0124 (by decide +kernel) )) scalar065_12)

theorem coefficient_0630_0005 :
    rowColumnCheck integerGrams directData pair0630 5 = true :=
  row_decoded_column integerGrams directData pair0630 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair0005 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0630
    pair0005 10 15 0 5 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query0630.permutations pair_query0005.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0630 pair0005 630 5 12 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query0630 pair_query0005 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 5 15 204 2 17 22 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0670
    ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 0 15 192 2 22 0 28 1 1
    12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query0675 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0616
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 5 10 192 2 17 27 28 1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1005 ordered_query0345
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 0 10 204 2 27 0 28 1 1 12875701554952160401888931520
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) )) scalar056_04)

theorem coefficient_0630_0070 :
    rowColumnCheck integerGrams directData pair0630 70 = true :=
  row_decoded_column integerGrams directData pair0630 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair0070 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0630 pair0070 10 15 1 4 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0630.permutations
    pair_query0070.permutations (row_hnum_of_cached_queries integerGrams directData pair0630 pair0070 630 70 12 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0630
    pair_query0070 holo_map012 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 4 15 196 2 18 20 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0671 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 4 1 15 200 2 21 8 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0674 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 4 10 200 2 19 24 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1006 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 4 1 10 196 2 25 9 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query1009 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709 (by decide +kernel) )) scalar056_12)

theorem coefficient_0630_0138 :
    rowColumnCheck integerGrams directData pair0630 138 = true :=
  row_decoded_column integerGrams directData pair0630 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair0138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0630 pair0138 10 15 2 7 0 0 0 0 0 pair_query0630.permutations pair_query0138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0630 pair0138 630 138 12 2 12 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0630 pair_query0138 holo_map012 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 7
    15 68 1 12 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0503 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 7 2 15 72 2 22 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0677 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0624 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 7 10 72 2 19 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 2 10 68 1 33 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1322 (by decide +kernel) )) scalar065_10)

theorem coefficient_0630_0201 :
    rowColumnCheck integerGrams directData pair0630 201 = true :=
  row_decoded_column integerGrams directData pair0630 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair0201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0630 pair0201 10 15 3 6 0 0 0 0 0 pair_query0630.permutations pair_query0201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0630 pair0201 630 201 12 2 12 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0630 pair_query0201 holo_map012 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3 6
    15 76 2 18 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 6 3 15 64 1 22 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0883 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 6 10 64 1 13 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 3 10 76 2 27 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1011 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_0630_0513 :
    rowColumnCheck integerGrams directData pair0630 513 = true :=
  row_decoded_column integerGrams directData pair0630 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair0513 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0630 pair0513 10 15 8 13 0 0 0 0 0 pair_query0630.permutations pair_query0513.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0630 pair0513 630 513 12 2 12 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0630 pair_query0513 holo_map012 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8
    13 15 136 1 12 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0503 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 13 8 15 132 2 22 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0683 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 13 10 132 2 25 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 8 10 136 1 33 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1322 (by decide +kernel) )) scalar065_10)

theorem coefficient_0630_0570 :
    rowColumnCheck integerGrams directData pair0630 570 = true :=
  row_decoded_column integerGrams directData pair0630 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair0570 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0630 pair0570 10 15 9 12 0 0 0 0 0 pair_query0630.permutations pair_query0570.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0630 pair0570 630 570 12 2 12 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0630 pair_query0570 holo_map012 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9
    12 15 128 1 22 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0883 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 12 9 15 140 2 21 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 12 10 140 2 27 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 9 10 128 1 13 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0613
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0552 (by decide +kernel) )) scalar065_10)

theorem coefficient_0630_0630 :
    rowColumnCheck integerGrams directData pair0630 630 = true :=
  row_decoded_column integerGrams directData pair0630 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair0630 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0630
    pair0630 10 15 10 15 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query0630.permutations pair_query0630.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0630 pair0630 630 630 12 2 12 12 14 1 1 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query0630 pair_query0630 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 15 15 0 0 10 15 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 10 15 12 2 22 22
    28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query0685 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0638
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 15 10 12 2 27 27 28 1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1015 ordered_query1015
    mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 10 10 0 0 15 10 67 1 1 7166327799605917331454024960
    7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query1020 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1015 (by decide +kernel) ))
    scalar056_15)

theorem coefficient_0630_0685 :
    rowColumnCheck integerGrams directData pair0630 685 = true :=
  row_decoded_column integerGrams directData pair0630 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair0685 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0630 pair0685 10 15 11 14 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query0630.permutations
    pair_query0685.permutations (row_hnum_of_cached_queries integerGrams directData pair0630 pair0685 630 685 12 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query0630
    pair_query0685 holo_map012 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 14 15 8 1 22 23 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070)
    IntegerQuarticData.mixed1 ordered_query0681 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0903 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 11 15 4 1 22 23 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query0684 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0903 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 14 10 4 1 33 32 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1016
    ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 11 10 8 1 33 32 40 1 1
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1019 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1352
    (by decide +kernel) )) scalar056_11)

theorem coefficient_0630_1006 :
    rowColumnCheck integerGrams directData pair0630 1006 = true :=
  row_decoded_column integerGrams directData pair0630 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair1006 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0630 pair1006 10 15 17 20 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0630.permutations
    pair_query1006.permutations (row_hnum_of_cached_queries integerGrams directData pair0630 pair1006 630 1006 12 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0630
    pair_query1006 holo_map012 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 20 15 198 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0687 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 20 17 15 202 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0690 ordered_query1154 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 20 10 202 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1022 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 20 17 10 198 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1025 ordered_query1149 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0630_1335 :
    rowColumnCheck integerGrams directData pair0630 1335 = true :=
  row_decoded_column integerGrams directData pair0630 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair1335 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0630 pair1335 10 15 24 27 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0630.permutations
    pair_query1335.permutations (row_hnum_of_cached_queries integerGrams directData pair0630 pair1335 630 1335 12 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0630
    pair_query1335 holo_map012 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24 27 15 230 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0694 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 27 24 15 234 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0697 ordered_query1623 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 27 10 234 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1029 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 27 24 10 230 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1032 ordered_query1618 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0630_1615 :
    rowColumnCheck integerGrams directData pair0630 1615 = true :=
  row_decoded_column integerGrams directData pair0630 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair1615 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0630 pair1615 10 15 31 34 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0630.permutations
    pair_query1615.permutations (row_hnum_of_cached_queries integerGrams directData pair0630 pair1615 630 1615 12 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0630
    pair_query1615 holo_map012 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 31 34 15 228 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0701 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 34 31 15 232 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0704 ordered_query2092 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 34 10 232 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1036 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 34 31 10 228 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1039 ordered_query2087 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0630_1846 :
    rowColumnCheck integerGrams directData pair0630 1846 = true :=
  row_decoded_column integerGrams directData pair0630 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair1846 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0630 pair1846 10 15 38 41 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0630.permutations
    pair_query1846.permutations (row_hnum_of_cached_queries integerGrams directData pair0630 pair1846 630 1846 12 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0630
    pair_query1846 holo_map012 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 41 15 197 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0708 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 41 38 15 201 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0711 ordered_query2561 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 41 10 201 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1043 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 41 38 10 197 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1046 ordered_query2556 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0630_2091 :
    rowColumnCheck integerGrams directData pair0630 2091 = true :=
  row_decoded_column integerGrams directData pair0630 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair2091 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0630 pair2091 10 15 48 51 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0630.permutations
    pair_query2091.permutations (row_hnum_of_cached_queries integerGrams directData pair0630 pair2091 630 2091 12 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0630
    pair_query2091 holo_map012 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48 51 15 213 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0718 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 51 48 15 217 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0721 ordered_query3231 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 51 10 217 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1053 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 51 48 10 213 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1056 ordered_query3226 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0630_2236 :
    rowColumnCheck integerGrams directData pair0630 2236 = true :=
  row_decoded_column integerGrams directData pair0630 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0630 pair2236 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0630 pair2236 10 15 58 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0630.permutations
    pair_query2236.permutations (row_hnum_of_cached_queries integerGrams directData pair0630 pair2236 630 2236 12 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0630
    pair_query2236 holo_map012 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 58 61 15 212 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0728 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 61 58 15 216 3 5 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0731 ordered_query3901 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 61 10 216 3 4 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1063 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0085 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 61 58 10 212 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1066 ordered_query3896 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_0631_0152 :
    rowColumnCheck integerGrams directData pair0631 152 = true :=
  row_decoded_column integerGrams directData pair0631 pair0152 152 pair_query0152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair0152 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0631
    pair0152 10 16 2 21 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0631.permutations pair_query0152.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0631 pair0152 631 152 206 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0631 pair_query0152 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 21 16 68 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0672 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 2 16 138 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0691 ordered_query0150 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 2 21 10 138 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1074 ordered_query1417 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 2 10 68 1 4 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0162 (by decide +kernel) )) scalar036_02)

theorem coefficient_0631_0403 :
    rowColumnCheck integerGrams directData pair0631 403 = true :=
  row_decoded_column integerGrams directData pair0631 pair0403 403 pair_query0403.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair0403 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0631 pair0403 10 16 6 22 0 0 0 0 0 pair_query0631.permutations pair_query0403.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0631 pair0403 631 403 206 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0631 pair_query0403 holo_map206 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6
    22 16 64 1 22 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 22 6 16 142 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0692 ordered_query0418 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 6 22 10 142 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1078 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 6 10 64 1 4 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0631_0518 :
    rowColumnCheck integerGrams directData pair0631 518 = true :=
  row_decoded_column integerGrams directData pair0631 pair0518 518 pair_query0518.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair0518 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0631
    pair0518 10 16 8 18 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0631.permutations pair_query0518.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0631 pair0518 631 518 206 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0631 pair_query0518 holo_map206
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 18 16 136 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0678 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 8 16 70 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0688 ordered_query0552 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 8 18 10 70 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1080 ordered_query1216 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 8 10 136 1 4 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0162 (by decide +kernel) )) scalar036_02)

theorem coefficient_0631_0577 :
    rowColumnCheck integerGrams directData pair0631 577 = true :=
  row_decoded_column integerGrams directData pair0631 pair0577 577 pair_query0577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair0577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0631 pair0577 10 16 9 19 0 0 0 0 0 pair_query0631.permutations pair_query0577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0631 pair0577 631 577 206 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0631 pair_query0577 holo_map206 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9
    19 16 128 1 22 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 19 9 16 78 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0689 ordered_query0619 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 9 19 10 78 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1081 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 9 10 128 1 4 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0631_0631 :
    rowColumnCheck integerGrams directData pair0631 631 = true :=
  row_decoded_column integerGrams directData pair0631 pair0631 631 pair_query0631.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair0631 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0631 pair0631 10 16 10 16 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0631.permutations
    pair_query0631.permutations (row_hnum_of_cached_queries integerGrams directData pair0631 pair0631 631 631 206 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0631
    pair_query0631 holo_map206 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 16 16 0 0 10 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0680 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0686 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 16 10 16 206 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0686 ordered_query0686 mixed_map206 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 10 16 10 206 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1082 ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    16 10 10 0 0 16 10 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1088 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1082 (by decide +kernel) )) scalar036_03)

theorem coefficient_0631_0688 :
    rowColumnCheck integerGrams directData pair0631 688 = true :=
  row_decoded_column integerGrams directData pair0631 pair0688 688 pair_query0688.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair0688 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0631 pair0688 10 16 11 17 0 0 0 0 0 pair_query0631.permutations pair_query0688.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0631 pair0688 631 688 206 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0631 pair_query0688 holo_map206 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 17 16 8 1 22 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 17 11 16 198 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0687 ordered_query0753 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 11 17 10 198 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1083 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 11 10 8 1 4 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0631_0853 :
    rowColumnCheck integerGrams directData pair0631 853 = true :=
  row_decoded_column integerGrams directData pair0631 pair0853 853 pair_query0853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair0853 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0631 pair0853 10 16 14 20 0 0 0 0 0 pair_query0631.permutations pair_query0853.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0631 pair0853 631 853 206 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0631 pair_query0853 holo_map206 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 20 16 4 1 22 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0894 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 20 14 16 202 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0690 ordered_query0954 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 14 20 10 202 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1086 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 14 10 4 1 4 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_0631_1385 :
    rowColumnCheck integerGrams directData pair0631 1385 = true :=
  row_decoded_column integerGrams directData pair0631 pair1385 1385 pair_query1385.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair1385 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0631 pair1385 10 16 25 35 0 0 0 0 0 pair_query0631.permutations pair_query1385.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0631 pair1385 631 1385 206 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0631 pair_query1385 holo_map206 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25
    35 16 102 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0695 ordered_query2361 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 35 25 16 168 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0705 ordered_query1691 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 25 35 10 168 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1097 ordered_query2355
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 35 25 10 102 2 20 12 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1107 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0631_1502 :
    rowColumnCheck integerGrams directData pair0631 1502 = true :=
  row_decoded_column integerGrams directData pair0631 pair1502 1502 pair_query1502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0631 pair1502 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0631 pair1502 10 16 28 32 0 0 0 0 0 pair_query0631.permutations pair_query1502.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0631 pair1502 631 1502 206 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0631 pair_query1502 holo_map206 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28
    32 16 170 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0698 ordered_query2160 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 32 28 16 100 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0702 ordered_query1892 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 28 32 10 100 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1100 ordered_query2154
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 32 28 10 170 2 20 12 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1104 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0632_0216 :
    rowColumnCheck integerGrams directData pair0632 216 = true :=
  row_decoded_column integerGrams directData pair0632 pair0216 216 pair_query0216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0632 pair0216 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0632 pair0216 10 17 3 21 0 0 0 0 0 pair_query0632.permutations pair_query0216.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0632 pair0216 632 216 198 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0632 pair_query0216 holo_map198 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3
    21 17 76 2 18 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 21 3 17 138 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0691 ordered_query0218 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 3 21 10 138 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1142 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 3 10 76 2 2 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
