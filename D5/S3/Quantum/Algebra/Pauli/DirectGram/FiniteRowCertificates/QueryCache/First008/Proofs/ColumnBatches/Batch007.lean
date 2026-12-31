/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch007.coefficient_0542_0769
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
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

theorem coefficient_0542_0769 :
    rowColumnCheck integerGrams directData pair0542 769 = true :=
  row_decoded_column integerGrams directData pair0542 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair0769 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0542 pair0769 8 42 12 43 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0542.permutations
    pair_query0769.permutations (row_hnum_of_cached_queries integerGrams directData pair0542 pair0769 542 769 1 1 5 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0542
    pair_query0769 holo_map001 holo_dim1 holo_nums1 entry_holo1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 43 42 4 1 20 37 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0837 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    43 12 42 5 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0579 ordered_query0846 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 12 43 8 5 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2826
    ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 12 8 4 1 27 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2857 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1110
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0542_0980 :
    rowColumnCheck integerGrams directData pair0542 980 = true :=
  row_decoded_column integerGrams directData pair0542 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair0980 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542
    pair0980 8 42 16 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0542.permutations pair_query0980.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0542 pair0980 542 980 1 1 5 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0542 pair_query0980 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 44 42 70 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0552 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 44 16 42 71 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0580 ordered_query1114 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 16 44 8 71 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2830 ordered_query2956 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 16 8 70 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2858 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0542_1310 :
    rowColumnCheck integerGrams directData pair0542 1310 = true :=
  row_decoded_column integerGrams directData pair0542 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair1310 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542
    pair1310 8 42 23 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0542.permutations pair_query1310.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0542 pair1310 542 1310 1 1 5 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0542 pair_query1310 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 45 42 102 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0559 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 45 23 42 103 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0581 ordered_query1583 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 23 45 8 103 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2837 ordered_query3023 mixed_map103
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 23 8 102 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2859 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0542_1591 :
    rowColumnCheck integerGrams directData pair0542 1591 = true :=
  row_decoded_column integerGrams directData pair0542 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair1591 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542
    pair1591 8 42 30 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0542.permutations pair_query1591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0542 pair1591 542 1591 1 1 5 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0542 pair_query1591 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 46 42 100 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0566 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 46
    30 42 101 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0582 ordered_query2052 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 30 46 8 101 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2844 ordered_query3090 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 46
    30 8 100 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2860 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0542_2078 :
    rowColumnCheck integerGrams directData pair0542 2078 = true :=
  row_decoded_column integerGrams directData pair0542 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2078 8 42 47 57 0 0 0 0 0 pair_query0542.permutations pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2078 542 2078 1 1 5 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47
    57 42 85 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0583 ordered_query3861 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 57 47 42 84 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0593 ordered_query3191 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 47 57 8 84 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2861 ordered_query3827
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 47 8 85 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2871 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2098 :
    rowColumnCheck integerGrams directData pair0542 2098 = true :=
  row_decoded_column integerGrams directData pair0542 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2098 8 42 48 58 0 0 0 0 0 pair_query0542.permutations pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2098 542 2098 1 1 5 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 48
    58 42 93 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0584 ordered_query3928 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 58 48 42 92 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0594 ordered_query3258 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 48 58 8 92 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2862 ordered_query3894 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 58 48 8 93 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2872 ordered_query3224 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2117 :
    rowColumnCheck integerGrams directData pair0542 2117 = true :=
  row_decoded_column integerGrams directData pair0542 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2117 8 42 49 59 0 0 0 0 0 pair_query0542.permutations pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2117 542 2117 1 1 5 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 49
    59 42 221 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0585 ordered_query3995 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 59 49 42 220 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0595 ordered_query3325 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 49 59 8 220 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2863 ordered_query3961 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 59 49 8 221 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2873 ordered_query3291 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2135 :
    rowColumnCheck integerGrams directData pair0542 2135 = true :=
  row_decoded_column integerGrams directData pair0542 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2135 8 42 50 60 0 0 0 0 0 pair_query0542.permutations pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2135 542 2135 1 1 5 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 50
    60 42 213 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0586 ordered_query4062 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 60 50 42 212 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0596 ordered_query3392 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 50 60 8 212 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2864 ordered_query4028 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 60 50 8 213 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2874 ordered_query3358 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2152 :
    rowColumnCheck integerGrams directData pair0542 2152 = true :=
  row_decoded_column integerGrams directData pair0542 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2152 8 42 51 61 0 0 0 0 0 pair_query0542.permutations pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2152 542 2152 1 1 5 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 51
    61 42 81 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query4129 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 61 51 42 80 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query3459 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 51 61 8 80 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2865 ordered_query4095
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 61 51 8 81 2 22 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2875 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2168 :
    rowColumnCheck integerGrams directData pair0542 2168 = true :=
  row_decoded_column integerGrams directData pair0542 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2168 8 42 52 62 0 0 0 0 0 pair_query0542.permutations pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2168 542 2168 1 1 5 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52
    62 42 17 1 5 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query4196 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 52 42 16 1 5 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 52 62 8 16 1 35 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2866 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1415 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 62 52 8 17 1 25 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2876 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1015 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2183 :
    rowColumnCheck integerGrams directData pair0542 2183 = true :=
  row_decoded_column integerGrams directData pair0542 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2183 8 42 53 63 0 0 0 0 0 pair_query0542.permutations pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2183 542 2183 1 1 5 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 53
    63 42 21 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query4263 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 53 42 20 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query3593 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 53 63 8 20 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2867 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 63 53 8 21 2 22 19 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2877 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2197 :
    rowColumnCheck integerGrams directData pair0542 2197 = true :=
  row_decoded_column integerGrams directData pair0542 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2197 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2197 8 42 54 64 0 0 0 0 0 pair_query0542.permutations pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2197 542 2197 1 1 5 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 54
    64 42 87 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query4330 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 64 54 42 86 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0600 ordered_query3660 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 54 64 8 86 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2868 ordered_query4296
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 64 54 8 87 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2878 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2210 :
    rowColumnCheck integerGrams directData pair0542 2210 = true :=
  row_decoded_column integerGrams directData pair0542 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2210 8 42 55 65 0 0 0 0 0 pair_query0542.permutations pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2210 542 2210 1 1 5 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 55
    65 42 119 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query4397 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 65 55 42 118 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0601 ordered_query3727 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 55 65 8 118 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2869 ordered_query4363
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 65 55 8 119 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2879 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0542_2222 :
    rowColumnCheck integerGrams directData pair0542 2222 = true :=
  row_decoded_column integerGrams directData pair0542 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0542 pair2222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0542 pair2222 8 42 56 66 0 0 0 0 0 pair_query0542.permutations pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0542 pair2222 542 2222 1 1 5 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0542 pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 56
    66 42 117 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query4464 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 66 56 42 116 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0602 ordered_query3794 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 56 66 8 116 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2870 ordered_query4430
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 66 56 8 117 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2880 ordered_query3760 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_0041 :
    rowColumnCheck integerGrams directData pair0543 41 = true :=
  row_decoded_column integerGrams directData pair0543 pair0041 41 pair_query0041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0041 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair0041 8 43 0 41 0 0 0 0 0 pair_query0543.permutations pair_query0041.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair0041 543 41 5 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0041 holo_map005 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 41 43
    68 1 10 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0427 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 41 0 43 65 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 0 41 8 65 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2881 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 0 8 68 1 37 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1480 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_0295 :
    rowColumnCheck integerGrams directData pair0543 295 = true :=
  row_decoded_column integerGrams directData pair0543 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair0295 8 43 4 37 0 0 0 0 0 pair_query0543.permutations pair_query0295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair0295 543 295 5 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0295 holo_map005 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 37
    43 64 1 20 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0807 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 37 4 43 69 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0573 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 4 37 8 69 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 4 8 64 1 17 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2918 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_0358 :
    rowColumnCheck integerGrams directData pair0543 358 = true :=
  row_decoded_column integerGrams directData pair0543 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0358 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair0358 8 43 5 38 0 0 0 0 0 pair_query0543.permutations pair_query0358.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair0358 543 358 5 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0358 holo_map005 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 38
    43 72 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 38 5 43 77 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0574 ordered_query0378 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0023 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 5 38 8 77 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2886 ordered_query2554 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 5 8 72 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0343 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_0420 :
    rowColumnCheck integerGrams directData pair0543 420 = true :=
  row_decoded_column integerGrams directData pair0543 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0420 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair0420 8 43 6 39 0 0 0 0 0 pair_query0543.permutations pair_query0420.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair0420 543 420 5 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0420 holo_map005 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 39
    43 200 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 39 6 43 205 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0575 ordered_query0445 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 39 8 205 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2887 ordered_query2621 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 6 8 200 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2920 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_0481 :
    rowColumnCheck integerGrams directData pair0543 481 = true :=
  row_decoded_column integerGrams directData pair0543 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0481 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair0481 8 43 7 40 0 0 0 0 0 pair_query0543.permutations pair_query0481.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair0481 543 481 5 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query0481 holo_map005 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 40
    43 192 2 20 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 40 7 43 197 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0576 ordered_query0512 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 7 40 8 197 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2888 ordered_query2688 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 7 8 192 2 14 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2921 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0417 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_0543 :
    rowColumnCheck integerGrams directData pair0543 543 = true :=
  row_decoded_column integerGrams directData pair0543 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0543 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0543 pair0543 8 43 8 43 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0543.permutations
    pair_query0543.permutations (row_hnum_of_cached_queries integerGrams directData pair0543 pair0543 543 543 5 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0543
    pair_query0543 holo_map005 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 43 43 0 0 8 43 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0579 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 43 8 43 5 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0579 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 8 43 8 5 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2889 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    43 8 8 0 0 43 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2924 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2889 (by decide +kernel) )) scalar047_03)

theorem coefficient_0543_0768 :
    rowColumnCheck integerGrams directData pair0543 768 = true :=
  row_decoded_column integerGrams directData pair0543 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair0768 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0543 pair0768 8 43 12 42 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0543.permutations
    pair_query0768.permutations (row_hnum_of_cached_queries integerGrams directData pair0543 pair0768 543 768 5 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0543
    pair_query0768 holo_map005 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 42 43 4 1 20 27 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0827 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 12 43 1 1 5 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0578 ordered_query0847 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 12 42 8 1 1 16 15 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query2893 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 43 42 12 8 4 1 37 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2923 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1510 (by decide +kernel) )) scalar030_02)

theorem coefficient_0543_1174 :
    rowColumnCheck integerGrams directData pair0543 1174 = true :=
  row_decoded_column integerGrams directData pair0543 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair1174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair1174 8 43 20 44 0 0 0 0 0 pair_query0543.permutations pair_query1174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair1174 543 1174 5 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query1174 holo_map005 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20 44
    43 66 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 44 20 43 71 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query1383 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0003
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 20 44 8 71 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2901 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 44 20 8 66 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2925 ordered_query1348 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_1476 :
    rowColumnCheck integerGrams directData pair0543 1476 = true :=
  row_decoded_column integerGrams directData pair0543 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair1476 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair1476 8 43 27 45 0 0 0 0 0 pair_query0543.permutations pair_query1476.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair1476 543 1476 5 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query1476 holo_map005 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 27 45
    43 98 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 45 27 43 103 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query1852 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0003
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 27 45 8 103 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2908 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45 27 8 98 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2926 ordered_query1817 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_1729 :
    rowColumnCheck integerGrams directData pair0543 1729 = true :=
  row_decoded_column integerGrams directData pair0543 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair1729 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair1729 8 43 34 46 0 0 0 0 0 pair_query0543.permutations pair_query1729.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair1729 543 1729 5 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query1729 holo_map005 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 34 46
    43 96 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 46 34 43 101 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query2321 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 34 46 8 101 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2915 ordered_query3090
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 46 34 8 96 2 5 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2927 ordered_query2286 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_2082 :
    rowColumnCheck integerGrams directData pair0543 2082 = true :=
  row_decoded_column integerGrams directData pair0543 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair2082 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543
    pair2082 8 43 47 61 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0543.permutations pair_query2082.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0543 pair2082 543 2082 5 2 8 10 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0543 pair_query2082 holo_map005
    holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 61 43 85 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0583 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 61 47 43 80 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0597 ordered_query3192 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 47 61 8 80 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2928
    ordered_query4095 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 47 8 85 2 23 10 28
    1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2942 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0543_2148 :
    rowColumnCheck integerGrams directData pair0543 2148 = true :=
  row_decoded_column integerGrams directData pair0543 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair2148 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0543 pair2148 8 43 51 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0543.permutations
    pair_query2148.permutations (row_hnum_of_cached_queries integerGrams directData pair0543 pair2148 543 2148 5 2 8 11 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0543
    pair_query2148 holo_map005 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 51 57 43 81 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0587 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 57 51 43 84 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0593 ordered_query3460
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 57 8 84 2 27 10 28 1 1
    (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2932 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 57 51 8 81 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query2938
    ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0543_2169 :
    rowColumnCheck integerGrams directData pair0543 2169 = true :=
  row_decoded_column integerGrams directData pair0543 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair2169 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair2169 8 43 52 63 0 0 0 0 0 pair_query0543.permutations pair_query2169.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair2169 543 2169 5 2 8 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query2169 holo_map005 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52
    63 43 17 1 5 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 63 52 43 20 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query3527 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 52 63 8 20 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2933 ordered_query4229
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 63 52 8 17 1 26 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2944 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1055 (by decide +kernel) )) scalar065_10)

theorem coefficient_0543_2182 :
    rowColumnCheck integerGrams directData pair0543 2182 = true :=
  row_decoded_column integerGrams directData pair0543 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0543 pair2182 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0543 pair2182 8 43 53 62 0 0 0 0 0 pair_query0543.permutations pair_query2182.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0543 pair2182 543 2182 5 2 8 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0543 pair_query2182 holo_map005 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 53
    62 43 21 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 53 43 16 1 5 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 62 8 16 1 36 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2934 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 62 53 8 21 2 23 19 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2943 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0544_0544 :
    rowColumnCheck integerGrams directData pair0544 544 = true :=
  row_decoded_column integerGrams directData pair0544 pair0544 544 pair_query0544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair0544 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0544 pair0544 8 44 8 44 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0544.permutations
    pair_query0544.permutations (row_hnum_of_cached_queries integerGrams directData pair0544 pair0544 544 544 71 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0544
    pair_query0544 holo_map071 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 44 44 0 0 8 44 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0580 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 44 8 44 71 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0580 ordered_query0580 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 8 44 8 71 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2956 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    44 8 8 0 0 44 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2992 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2956 (by decide +kernel) )) scalar030_06)

theorem coefficient_0544_0978 :
    rowColumnCheck integerGrams directData pair0544 978 = true :=
  row_decoded_column integerGrams directData pair0544 pair0978 978 pair_query0978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair0978 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0544
    pair0978 8 44 16 42 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0544.permutations pair_query0978.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0544 pair0978 544 978 71 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0544 pair_query0978 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 42 44 70 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0552 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 16 44 1 1 5 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0578 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 16 42 8 1 1 17 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2964
    ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 42 16 8 70 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2990 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0544_1173 :
    rowColumnCheck integerGrams directData pair0544 1173 = true :=
  row_decoded_column integerGrams directData pair0544 pair1173 1173 pair_query1173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair1173 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0544 pair1173 8 44 20 43 0 0 0 0 0 pair_query0544.permutations pair_query1173.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0544 pair1173 544 1173 71 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0544 pair_query1173 holo_map071 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20
    43 44 66 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 43 20 44 5 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query1384 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 20 43 8 5 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2968 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 43 20 8 66 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2991 ordered_query1348 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0544_1213 :
    rowColumnCheck integerGrams directData pair0544 1213 = true :=
  row_decoded_column integerGrams directData pair0544 pair1213 1213 pair_query1213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair1213 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0544
    pair1213 8 44 21 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0544.permutations pair_query1213.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0544 pair1213 544 1213 71 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0544 pair_query1213 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 37 44 2 1 5 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0557 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37
    21 44 69 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0573 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 37 8 69 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2969
    ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 21 8 2 1 17 15 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2985 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0695 (by decide +kernel) )) scalar030_03)

theorem coefficient_0544_1262 :
    rowColumnCheck integerGrams directData pair0544 1262 = true :=
  row_decoded_column integerGrams directData pair0544 pair1262 1262 pair_query1262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair1262 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0544 pair1262 8 44 22 41 0 0 0 0 0 pair_query0544.permutations pair_query1262.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0544 pair1262 544 1262 71 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0544 pair_query1262 holo_map071 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22
    41 44 6 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query2791 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 41 22 44 65 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query1518 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 22 41 8 65 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2970 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 41 22 8 6 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2989 ordered_query1482 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0544_1516 :
    rowColumnCheck integerGrams directData pair0544 1516 = true :=
  row_decoded_column integerGrams directData pair0544 pair1516 1516 pair_query1516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair1516 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0544 pair1516 8 44 28 46 0 0 0 0 0 pair_query0544.permutations pair_query1516.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0544 pair1516 544 1516 71 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0544 pair_query1516 holo_map071 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 46
    44 34 1 5 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 46 28 44 101 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query1920 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 28 46 8 101 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2976 ordered_query3090
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 28 8 34 1 27 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2994 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1095 (by decide +kernel) )) scalar065_10)

theorem coefficient_0544_1760 :
    rowColumnCheck integerGrams directData pair0544 1760 = true :=
  row_decoded_column integerGrams directData pair0544 pair1760 1760 pair_query1760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair1760 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0544 pair1760 8 44 35 45 0 0 0 0 0 pair_query0544.permutations pair_query1760.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0544 pair1760 544 1760 71 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0544 pair_query1760 holo_map071 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 45
    44 32 1 5 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 45 35 44 103 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query2389 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 35 45 8 103 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2983 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 35 8 32 1 37 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1495 (by decide +kernel) )) scalar065_10)

theorem coefficient_0544_2170 :
    rowColumnCheck integerGrams directData pair0544 2170 = true :=
  row_decoded_column integerGrams directData pair0544 pair2170 2170 pair_query2170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair2170 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0544 pair2170 8 44 52 64 0 0 0 0 0 pair_query0544.permutations pair_query2170.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0544 pair2170 544 2170 71 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0544 pair_query2170 holo_map071 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 64
    44 17 1 5 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 64 52 44 86 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0600 ordered_query3528 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 52 64 8 86 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3000 ordered_query4296
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 64 52 8 17 1 27 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3012 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1095 (by decide +kernel) )) scalar065_10)

theorem coefficient_0544_2195 :
    rowColumnCheck integerGrams directData pair0544 2195 = true :=
  row_decoded_column integerGrams directData pair0544 pair2195 2195 pair_query2195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0544 pair2195 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0544 pair2195 8 44 54 62 0 0 0 0 0 pair_query0544.permutations pair_query2195.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0544 pair2195 544 2195 71 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0544 pair_query2195 holo_map071 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 54 62
    44 87 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query4198 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 62 54 44 16 1 5 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 62 8 16 1 37 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3002 ordered_query4162 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 62 54 8 87 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query3010 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0545_0545 :
    rowColumnCheck integerGrams directData pair0545 545 = true :=
  row_decoded_column integerGrams directData pair0545 pair0545 545 pair_query0545.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair0545 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0545 pair0545 8 45 8 45 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0545.permutations
    pair_query0545.permutations (row_hnum_of_cached_queries integerGrams directData pair0545 pair0545 545 545 103 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0545
    pair_query0545 holo_map103 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 45 45 0 0 8 45 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0581 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 45 8 45 103 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0581 ordered_query0581 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 8 45 8 103 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3023 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    45 8 8 0 0 45 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3060 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3023 (by decide +kernel) )) scalar030_06)

theorem coefficient_0545_1222 :
    rowColumnCheck integerGrams directData pair0545 1222 = true :=
  row_decoded_column integerGrams directData pair0545 pair1222 1222 pair_query1222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair1222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0545 pair1222 8 45 21 46 0 0 0 0 0 pair_query0545.permutations pair_query1222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0545 pair1222 545 1222 103 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0545 pair_query1222 holo_map103 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 46 45 2 1 5 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 46 21 45 101 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query1452 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 21 46 8 101 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3036 ordered_query3090
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 21 8 2 1 27 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3061 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1095 (by decide +kernel) )) scalar065_10)

theorem coefficient_0545_1307 :
    rowColumnCheck integerGrams directData pair0545 1307 = true :=
  row_decoded_column integerGrams directData pair0545 pair1307 1307 pair_query1307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair1307 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0545
    pair1307 8 45 23 42 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0545.permutations pair_query1307.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0545 pair1307 545 1307 103 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0545 pair_query1307 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 42 45 102 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0559 ordered_query2859 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42 23 45 1 1 5 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0578 ordered_query1586 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 23 42 8 1 1 18 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3038
    ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0735 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 42 23 8 102 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3057 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0545_1474 :
    rowColumnCheck integerGrams directData pair0545 1474 = true :=
  row_decoded_column integerGrams directData pair0545 pair1474 1474 pair_query1474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair1474 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0545 pair1474 8 45 27 43 0 0 0 0 0 pair_query0545.permutations pair_query1474.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0545 pair1474 545 1474 103 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0545 pair_query1474 holo_map103 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    27 43 45 98 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 43 27 45 5 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query1854 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 27 43 8 5 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3042 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 27 8 98 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3058 ordered_query1817 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0545_1507 :
    rowColumnCheck integerGrams directData pair0545 1507 = true :=
  row_decoded_column integerGrams directData pair0545 pair1507 1507 pair_query1507.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair1507 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0545
    pair1507 8 45 28 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0545.permutations pair_query1507.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0545 pair1507 545 1507 103 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0545 pair_query1507 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 37 45 34 1 5 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0564 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37
    28 45 69 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0573 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 37 8 69 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3043
    ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 28 8 34 1 17 15 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3052 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0695 (by decide +kernel) )) scalar030_03)

theorem coefficient_0545_1549 :
    rowColumnCheck integerGrams directData pair0545 1549 = true :=
  row_decoded_column integerGrams directData pair0545 pair1549 1549 pair_query1549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair1549 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0545 pair1549 8 45 29 41 0 0 0 0 0 pair_query0545.permutations pair_query1549.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0545 pair1549 545 1549 103 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0545 pair_query1549 holo_map103 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    29 41 45 38 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query2792 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 29 45 65 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query1988 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 29 41 8 65 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3044 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 41 29 8 38 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3056 ordered_query1951 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0545_1759 :
    rowColumnCheck integerGrams directData pair0545 1759 = true :=
  row_decoded_column integerGrams directData pair0545 pair1759 1759 pair_query1759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair1759 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0545 pair1759 8 45 35 44 0 0 0 0 0 pair_query0545.permutations pair_query1759.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0545 pair1759 545 1759 103 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0545 pair_query1759 holo_map103 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    35 44 45 32 1 5 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 44 35 45 71 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query2390 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 35 44 8 71 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3050 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 35 8 32 1 27 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3059 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1095 (by decide +kernel) )) scalar065_10)

theorem coefficient_0545_2171 :
    rowColumnCheck integerGrams directData pair0545 2171 = true :=
  row_decoded_column integerGrams directData pair0545 pair2171 2171 pair_query2171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair2171 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0545 pair2171 8 45 52 65 0 0 0 0 0 pair_query0545.permutations pair_query2171.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0545 pair2171 545 2171 103 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0545 pair_query2171 holo_map103 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52
    65 45 17 1 5 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query4400 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 65 52 45 118 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0601 ordered_query3529 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 52 65 8 118 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3067 ordered_query4363
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 65 52 8 17 1 28 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3080 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1135 (by decide +kernel) )) scalar065_10)

theorem coefficient_0545_2207 :
    rowColumnCheck integerGrams directData pair0545 2207 = true :=
  row_decoded_column integerGrams directData pair0545 pair2207 2207 pair_query2207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0545 pair2207 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0545 pair2207 8 45 55 62 0 0 0 0 0 pair_query0545.permutations pair_query2207.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0545 pair2207 545 2207 103 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0545 pair_query2207 holo_map103 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 55
    62 45 119 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query4199 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 55 45 16 1 5 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 55 62 8 16 1 38 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3070 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 62 55 8 119 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3077 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0546_0546 :
    rowColumnCheck integerGrams directData pair0546 546 = true :=
  row_decoded_column integerGrams directData pair0546 pair0546 546 pair_query0546.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair0546 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0546 pair0546 8 46 8 46 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0546.permutations
    pair_query0546.permutations (row_hnum_of_cached_queries integerGrams directData pair0546 pair0546 546 546 101 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0546
    pair_query0546 holo_map101 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 46 46 0 0 8 46 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0582 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 46 8 46 101 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0582 ordered_query0582 First066Data.first066_mixed_map101
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 8 46 8 101 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3090 ordered_query3090 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 46 8 8 0 0 46 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3128 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3090 (by decide +kernel) )) scalar030_06)

theorem coefficient_0546_1221 :
    rowColumnCheck integerGrams directData pair0546 1221 = true :=
  row_decoded_column integerGrams directData pair0546 pair1221 1221 pair_query1221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1221 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0546 pair1221 8 46 21 45 0 0 0 0 0 pair_query0546.permutations pair_query1221.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0546 pair1221 546 1221 101 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1221 holo_map101 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 45 46 2 1 5 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 45 21 46 103 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query1453 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 21 45 8 103 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3103 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 21 8 2 1 37 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3127 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1495 (by decide +kernel) )) scalar065_10)

theorem coefficient_0546_1514 :
    rowColumnCheck integerGrams directData pair0546 1514 = true :=
  row_decoded_column integerGrams directData pair0546 pair1514 1514 pair_query1514.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1514 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0546 pair1514 8 46 28 44 0 0 0 0 0 pair_query0546.permutations pair_query1514.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0546 pair1514 546 1514 101 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1514 holo_map101 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    28 44 46 34 1 5 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 44 28 46 71 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query1922 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 28 44 8 71 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3110 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 28 8 34 1 37 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3126 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1495 (by decide +kernel) )) scalar065_10)

theorem coefficient_0546_1587 :
    rowColumnCheck integerGrams directData pair0546 1587 = true :=
  row_decoded_column integerGrams directData pair0546 pair1587 1587 pair_query1587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1587 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0546
    pair1587 8 46 30 42 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0546.permutations pair_query1587.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0546 pair1587 546 1587 101 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1587 holo_map101
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 42 46 100 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0566 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 42
    30 46 1 1 5 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0578 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 30 42 8 1 1 19 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3112 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0775 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 42 30 8 100 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3124 ordered_query2018 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) )) scalar030_04)

theorem coefficient_0546_1726 :
    rowColumnCheck integerGrams directData pair0546 1726 = true :=
  row_decoded_column integerGrams directData pair0546 pair1726 1726 pair_query1726.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1726 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0546 pair1726 8 46 34 43 0 0 0 0 0 pair_query0546.permutations pair_query1726.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0546 pair1726 546 1726 101 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1726 holo_map101 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    34 43 46 96 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 43 34 46 5 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 43 8 5 2 16 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3116 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 34 8 96 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3125 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0546_1752 :
    rowColumnCheck integerGrams directData pair0546 1752 = true :=
  row_decoded_column integerGrams directData pair0546 pair1752 1752 pair_query1752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1752 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0546
    pair1752 8 46 35 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0546.permutations pair_query1752.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0546 pair1752 546 1752 101 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1752 holo_map101
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 37 46 32 1 5 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0571 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37
    35 46 69 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0573 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 37 8 69 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3117
    ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 35 8 32 1 17 15 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3119 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0695 (by decide +kernel) )) scalar030_03)

theorem coefficient_0546_1787 :
    rowColumnCheck integerGrams directData pair0546 1787 = true :=
  row_decoded_column integerGrams directData pair0546 pair1787 1787 pair_query1787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair1787 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0546 pair1787 8 46 36 41 0 0 0 0 0 pair_query0546.permutations pair_query1787.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0546 pair1787 546 1787 101 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0546 pair_query1787 holo_map101 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    36 41 46 36 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 41 36 46 65 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 36 41 8 65 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3118 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 41 36 8 36 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3123 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0546_2172 :
    rowColumnCheck integerGrams directData pair0546 2172 = true :=
  row_decoded_column integerGrams directData pair0546 pair2172 2172 pair_query2172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair2172 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0546 pair2172 8 46 52 66 0 0 0 0 0 pair_query0546.permutations pair_query2172.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0546 pair2172 546 2172 101 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0546 pair_query2172 holo_map101 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52
    66 46 17 1 5 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0588 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 66 52 46 116 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0602 ordered_query3530 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 52 66 8 116 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3134 ordered_query4430
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66 52 8 17 1 29 15 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3148 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1175 (by decide +kernel) )) scalar065_10)

theorem coefficient_0546_2218 :
    rowColumnCheck integerGrams directData pair0546 2218 = true :=
  row_decoded_column integerGrams directData pair0546 pair2218 2218 pair_query2218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0546 pair2218 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0546 pair2218 8 46 56 62 0 0 0 0 0 pair_query0546.permutations pair_query2218.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0546 pair2218 546 2218 101 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0546 pair_query2218 holo_map101 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 56
    62 46 117 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query4200 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 56 46 16 1 5 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 62 8 16 1 39 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1575 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 62 56 8 117 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3144 ordered_query3760 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0547_0052 :
    rowColumnCheck integerGrams directData pair0547 52 = true :=
  row_decoded_column integerGrams directData pair0547 pair0052 52 pair_query0052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0052 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0547 pair0052 8 47 0 52 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0547.permutations
    pair_query0052.permutations (row_hnum_of_cached_queries integerGrams directData pair0547 pair0052 547 52 85 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0547
    pair_query0052 holo_map085 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 52 47 68 1 10 18 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    52 0 47 17 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0588 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 52 8 17 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 52 0 8 68 1 8 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3201 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0320 (by decide +kernel) )) scalar030_05)

theorem coefficient_0547_0311 :
    rowColumnCheck integerGrams directData pair0547 311 = true :=
  row_decoded_column integerGrams directData pair0547 pair0311 311 pair_query0311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0311 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0547 pair0311 8 47 4 53 0 0 0 0 0 pair_query0547.permutations pair_query0311.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0547 pair0311 547 311 85 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0311 holo_map085 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4
    53 47 64 1 20 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0818 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 53 4 47 21 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 53 8 21 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3153 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 4 8 64 1 8 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0350 (by decide +kernel) )) scalar065_10)

theorem coefficient_0547_0547 :
    rowColumnCheck integerGrams directData pair0547 547 = true :=
  row_decoded_column integerGrams directData pair0547 pair0547 547 pair_query0547.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0547 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0547
    pair0547 8 47 8 47 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0547.permutations pair_query0547.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0547 pair0547 547 547 85 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0547 holo_map085 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 47 47 0 0 8 47 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544
    ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0583 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 8 47 85 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0583 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 47 8 85 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3157 ordered_query3157 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 8 8 0 0 47 8 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3196 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3157 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0547_0606 :
    rowColumnCheck integerGrams directData pair0547 606 = true :=
  row_decoded_column integerGrams directData pair0547 pair0606 606 pair_query0606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0606 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0547 pair0606 8 47 9 48 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0547.permutations
    pair_query0606.permutations (row_hnum_of_cached_queries integerGrams directData pair0547 pair0606 547 606 85 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0547
    pair_query0606 holo_map085 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 48 47 8 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0545 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    48 9 47 93 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0584 ordered_query0650 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9 48 8 93 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3158
    ordered_query3224 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 9 8 8 1 8 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0332
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0547_0664 :
    rowColumnCheck integerGrams directData pair0547 664 = true :=
  row_decoded_column integerGrams directData pair0547 pair0664 664 pair_query0664.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0664 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0547 pair0664 8 47 10 49 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0547.permutations
    pair_query0664.permutations (row_hnum_of_cached_queries integerGrams directData pair0547 pair0664 547 664 85 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0547
    pair_query0664 holo_map085 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 49 47 136 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0546 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    49 10 47 221 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0585 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10 49 8 221 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3159
    ordered_query3291 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 49 10 8 136 1 8 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3198 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0332
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0547_0721 :
    rowColumnCheck integerGrams directData pair0547 721 = true :=
  row_decoded_column integerGrams directData pair0547 pair0721 721 pair_query0721.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0721 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0547 pair0721 8 47 11 50 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0547.permutations
    pair_query0721.permutations (row_hnum_of_cached_queries integerGrams directData pair0547 pair0721 547 721 85 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0547
    pair_query0721 holo_map085 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 50 47 128 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0547 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    50 11 47 213 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0586 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 50 8 213 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3160
    ordered_query3358 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 11 8 128 1 8 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3199 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0332
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0547_0777 :
    rowColumnCheck integerGrams directData pair0547 777 = true :=
  row_decoded_column integerGrams directData pair0547 pair0777 777 pair_query0777.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair0777 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0547 pair0777 8 47 12 51 0 0 0 0 0 pair_query0547.permutations pair_query0777.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0547 pair0777 547 777 85 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0547 pair_query0777 holo_map085 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    51 47 4 1 20 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0818 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 51 12 47 81 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 51 8 81 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3161 ordered_query3425 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 12 8 4 1 8 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0350 (by decide +kernel) )) scalar065_10)

theorem coefficient_0547_1230 :
    rowColumnCheck integerGrams directData pair0547 1230 = true :=
  row_decoded_column integerGrams directData pair0547 pair1230 1230 pair_query1230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1230 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0547 pair1230 8 47 21 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0547.permutations
    pair_query1230.permutations (row_hnum_of_cached_queries integerGrams directData pair0547 pair1230 547 1230 85 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0547
    pair_query1230 holo_map085 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 21 54 47 2 1 5 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0557 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 54 21 47 87 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0590 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21 54 8 87 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3170 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    54 21 8 2 1 8 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3203 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0335 (by decide +kernel) )) scalar063_03)

theorem coefficient_0547_1525 :
    rowColumnCheck integerGrams directData pair0547 1525 = true :=
  row_decoded_column integerGrams directData pair0547 pair1525 1525 pair_query1525.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1525 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0547 pair1525 8 47 28 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0547.permutations
    pair_query1525.permutations (row_hnum_of_cached_queries integerGrams directData pair0547 pair1525 547 1525 85 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0547
    pair_query1525 holo_map085 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 55 47 34 1 5 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0564 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 55 28 47 119 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0591 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 28 55 8 119 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3177 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    55 28 8 34 1 8 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3204 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0335 (by decide +kernel) )) scalar063_03)

theorem coefficient_0547_1771 :
    rowColumnCheck integerGrams directData pair0547 1771 = true :=
  row_decoded_column integerGrams directData pair0547 pair1771 1771 pair_query1771.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1771 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0547 pair1771 8 47 35 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0547.permutations
    pair_query1771.permutations (row_hnum_of_cached_queries integerGrams directData pair0547 pair1771 547 1771 85 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0547
    pair_query1771 holo_map085 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 35 56 47 32 1 5 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0571 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0218 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 56 35 47 117 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0592 ordered_query2392 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 35 56 8 117 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3184 ordered_query3760 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 56 35 8 32 1 8 15 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3205 ordered_query2353 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0335 (by decide +kernel) )) scalar063_03)

theorem coefficient_0547_1838 :
    rowColumnCheck integerGrams directData pair0547 1838 = true :=
  row_decoded_column integerGrams directData pair0547 pair1838 1838 pair_query1838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1838 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0547 pair1838 8 47 37 62 0 0 0 0 0 pair_query0547.permutations pair_query1838.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0547 pair1838 547 1838 85 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0547 pair_query1838 holo_map085 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    37 62 47 69 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0573 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 62 37 47 16 1 5 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0598 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 62 8 16 1 20 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query4162
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 37 8 69 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3211 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0547_1949 :
    rowColumnCheck integerGrams directData pair0547 1949 = true :=
  row_decoded_column integerGrams directData pair0547 pair1949 1949 pair_query1949.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1949 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0547 pair1949 8 47 41 63 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0547.permutations
    pair_query1949.permutations (row_hnum_of_cached_queries integerGrams directData pair0547 pair1949 547 1949 85 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0547
    pair_query1949 holo_map085 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 41 63 47 65 2 8 25 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0577 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    63 41 47 20 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0599 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 63 8 20 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3190 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 63 41 8 65 2 20 19 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3212 ordered_query2755 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0547_1968 :
    rowColumnCheck integerGrams directData pair0547 1968 = true :=
  row_decoded_column integerGrams directData pair0547 pair1968 1968 pair_query1968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0547 pair1968 8 47 42 57 0 0 0 0 0 pair_query0547.permutations pair_query1968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0547 pair1968 547 1968 85 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0547 pair_query1968 holo_map085 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    42 57 47 1 1 5 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0578 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 57 42 47 84 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0593 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 57 8 84 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query3827
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 42 8 1 1 20 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query2822 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0815 (by decide +kernel) )) scalar065_10)

theorem coefficient_0547_1996 :
    rowColumnCheck integerGrams directData pair0547 1996 = true :=
  row_decoded_column integerGrams directData pair0547 pair1996 1996 pair_query1996.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0547 pair1996 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0547
    pair1996 8 47 43 61 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0547.permutations pair_query1996.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0547 pair1996 547 1996 85 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0547 pair_query1996 holo_map085
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 43 61 47 5 2 8 25 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0579 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 61 43 47 80 2 8 25 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0597 ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 61 8 80 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3192
    ordered_query4095 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 61 43 8 5 2 20 19 28
    1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3210 ordered_query2889 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0548_0118 :
    rowColumnCheck integerGrams directData pair0548 118 = true :=
  row_decoded_column integerGrams directData pair0548 pair0118 118 pair_query0118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair0118 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0548
    pair0118 8 48 1 52 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0548.permutations pair_query0118.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0548 pair0118 548 118 93 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0548 pair_query0118 holo_map093
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 52 48 76 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 52 1 48 17 1 5 1 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0588 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 52 8 17 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3217
    ordered_query3492 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 1 8 76 2 6 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0169
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0548_0373 :
    rowColumnCheck integerGrams directData pair0548 373 = true :=
  row_decoded_column integerGrams directData pair0548 pair0373 373 pair_query0373.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0548 pair0373 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0548 pair0373 8 48 5 53 0 0 0 0 0 pair_query0548.permutations pair_query0373.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0548 pair0373 548 373 93 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0548 pair_query0373 holo_map093 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5
    53 48 72 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 53 5 48 21 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 5 53 8 21 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3221 ordered_query3559 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 5 8 72 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3269 ordered_query0343 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
