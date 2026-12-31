/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch011.coefficient_0319_0562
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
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

theorem coefficient_0319_0562 :
    rowColumnCheck integerGrams directData pair0319 562 = true :=
  row_decoded_column integerGrams directData pair0319 pair0562 562 pair_query0562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0562 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0319 pair0562 4 61 8 62 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0319.permutations
    pair_query0562.permutations (row_hnum_of_cached_queries integerGrams directData pair0319 pair0562 319 562 16 1 4 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0319
    pair_query0562 holo_map016 holo_dim1 holo_nums1 entry_holo1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 62 61 64 1 30 29 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0276 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 8 61 80 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0330 ordered_query0597
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 62 4 80 2 19 18 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4095 ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 8 4 64 1 39 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4149
    ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1580 (by decide +kernel) )) scalar057_01)

theorem coefficient_0319_0789 :
    rowColumnCheck integerGrams directData pair0319 789 = true :=
  row_decoded_column integerGrams directData pair0319 pair0789 789 pair_query0789.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0789 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0319 pair0789 4 61 12 63 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0319.permutations
    pair_query0789.permutations (row_hnum_of_cached_queries integerGrams directData pair0319 pair0789 319 789 16 1 4 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0319
    pair_query0789 holo_map016 holo_dim1 holo_nums1 entry_holo1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 63 61 68 1 20 39 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0280 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0839 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 12 61 84 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0331 ordered_query0865
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 12 63 4 84 2 18 19 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4099 ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 63 12 4 68 1 29 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4150
    ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1190 (by decide +kernel) )) scalar057_01)

theorem coefficient_0319_1000 :
    rowColumnCheck integerGrams directData pair0319 1000 = true :=
  row_decoded_column integerGrams directData pair0319 pair1000 1000 pair_query1000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1000 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319
    pair1000 4 61 16 64 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0319.permutations pair_query1000.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0319 pair1000 319 1000 16 1 4 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1000 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 64 61 6 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 64 16 61 22 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0332 ordered_query1133 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 16 64 4 22 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4103
    ordered_query4292 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 64 16 4 6 2 7 10 28 1
    1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4151 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0319_1330 :
    rowColumnCheck integerGrams directData pair0319 1330 = true :=
  row_decoded_column integerGrams directData pair0319 pair1330 1330 pair_query1330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1330 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319
    pair1330 4 61 23 65 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0319.permutations pair_query1330.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0319 pair1330 319 1330 16 1 4 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1330 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 65 61 38 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 65 23 61 54 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0333 ordered_query1602 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 23 65 4 54 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4110
    ordered_query4359 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 65 23 4 38 2 7 10 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4152 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0206
    (by decide +kernel) )) scalar057_04)

theorem coefficient_0319_1611 :
    rowColumnCheck integerGrams directData pair0319 1611 = true :=
  row_decoded_column integerGrams directData pair0319 pair1611 1611 pair_query1611.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1611 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319
    pair1611 4 61 30 66 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0319.permutations pair_query1611.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0319 pair1611 319 1611 16 1 4 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1611 holo_map016
    holo_dim1 holo_nums1 entry_holo1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 66 61 36 2 1 16 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0298 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 66
    30 61 52 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0334 ordered_query2071 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 30 66 4 52 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4117 ordered_query4426 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 66
    30 4 36 2 7 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4153 ordered_query2014 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0206 (by decide +kernel) )) scalar057_04)

theorem coefficient_0319_1823 :
    rowColumnCheck integerGrams directData pair0319 1823 = true :=
  row_decoded_column integerGrams directData pair0319 pair1823 1823 pair_query1823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1823 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair1823 4 61 37 47 0 0 0 0 0 pair_query0319.permutations pair_query1823.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair1823 319 1823 16 1 4 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1823 holo_map016 holo_dim1 holo_nums1 entry_holo1_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    37 47 61 5 2 1 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0305 ordered_query3210 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 47 37 61 21 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0315 ordered_query2540 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 37 47 4 21 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4124 ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 47 37 4 5 2 25 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4134 ordered_query2483 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_1853 :
    rowColumnCheck integerGrams directData pair0319 1853 = true :=
  row_decoded_column integerGrams directData pair0319 pair1853 1853 pair_query1853.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1853 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair1853 4 61 38 48 0 0 0 0 0 pair_query0319.permutations pair_query1853.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair1853 319 1853 16 1 4 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1853 holo_map016 holo_dim1 holo_nums1 entry_holo1_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    38 48 61 13 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0306 ordered_query3277 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 48 38 61 29 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0316 ordered_query2607 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 48 4 29 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4125 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 48 38 4 13 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4135 ordered_query2550 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_1882 :
    rowColumnCheck integerGrams directData pair0319 1882 = true :=
  row_decoded_column integerGrams directData pair0319 pair1882 1882 pair_query1882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1882 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair1882 4 61 39 49 0 0 0 0 0 pair_query0319.permutations pair_query1882.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair1882 319 1882 16 1 4 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1882 holo_map016 holo_dim1 holo_nums1 entry_holo1_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    39 49 61 141 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0307 ordered_query3344 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 49 39 61 157 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0317 ordered_query2674 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 49 4 157 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4126 ordered_query3287 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 49 39 4 141 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4136 ordered_query2617 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_1910 :
    rowColumnCheck integerGrams directData pair0319 1910 = true :=
  row_decoded_column integerGrams directData pair0319 pair1910 1910 pair_query1910.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1910 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair1910 4 61 40 50 0 0 0 0 0 pair_query0319.permutations pair_query1910.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair1910 319 1910 16 1 4 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1910 holo_map016 holo_dim1 holo_nums1 entry_holo1_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    40 50 61 133 3 1 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0308 ordered_query3411 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0032 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 50 40 61 149 3 1 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0318 ordered_query2741 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 50 4 149 3 17 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4127 ordered_query3354 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 50 40 4 133 3 17 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4137 ordered_query2684 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_1937 :
    rowColumnCheck integerGrams directData pair0319 1937 = true :=
  row_decoded_column integerGrams directData pair0319 pair1937 1937 pair_query1937.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1937 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair1937 4 61 41 51 0 0 0 0 0 pair_query0319.permutations pair_query1937.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair1937 319 1937 16 1 4 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1937 holo_map016 holo_dim1 holo_nums1 entry_holo1_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 51 61 1 1 4 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 41 61 17 1 4 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query2808 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 41 51 4 17 1 34 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4128 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 51 41 4 1 1 34 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4138 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1374 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_1963 :
    rowColumnCheck integerGrams directData pair0319 1963 = true :=
  row_decoded_column integerGrams directData pair0319 pair1963 1963 pair_query1963.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1963 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair1963 4 61 42 52 0 0 0 0 0 pair_query0319.permutations pair_query1963.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair1963 319 1963 16 1 4 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1963 holo_map016 holo_dim1 holo_nums1 entry_holo1_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    42 52 61 65 2 9 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query3545 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 42 61 81 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query2875 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 42 52 4 81 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4129 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 52 42 4 65 2 27 18 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4139 ordered_query2818
    mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_1988 :
    rowColumnCheck integerGrams directData pair0319 1988 = true :=
  row_decoded_column integerGrams directData pair0319 pair1988 1988 pair_query1988.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1988 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair1988 4 61 43 53 0 0 0 0 0 pair_query0319.permutations pair_query1988.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair1988 319 1988 16 1 4 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1988 holo_map016 holo_dim1 holo_nums1 entry_holo1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    43 53 61 69 2 8 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query3612 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 43 61 85 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query2942 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 43 53 4 85 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4130 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 53 43 4 69 2 26 19 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4140 ordered_query2885
    mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_2012 :
    rowColumnCheck integerGrams directData pair0319 2012 = true :=
  row_decoded_column integerGrams directData pair0319 pair2012 2012 pair_query2012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair2012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair2012 4 61 44 54 0 0 0 0 0 pair_query0319.permutations pair_query2012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair2012 319 2012 16 1 4 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query2012 holo_map016 holo_dim1 holo_nums1 entry_holo1_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    44 54 61 7 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query3679 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 54 44 61 23 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query3009 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 44 54 4 23 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4131 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 54 44 4 7 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4141 ordered_query2952 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_2035 :
    rowColumnCheck integerGrams directData pair0319 2035 = true :=
  row_decoded_column integerGrams directData pair0319 pair2035 2035 pair_query2035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair2035 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair2035 4 61 45 55 0 0 0 0 0 pair_query0319.permutations pair_query2035.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair2035 319 2035 16 1 4 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query2035 holo_map016 holo_dim1 holo_nums1 entry_holo1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    45 55 61 39 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query3746 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 45 61 55 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query3076 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 45 55 4 55 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4132 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 55 45 4 39 3 16 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4142 ordered_query3019 mixed_map039
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0319_2057 :
    rowColumnCheck integerGrams directData pair0319 2057 = true :=
  row_decoded_column integerGrams directData pair0319 pair2057 2057 pair_query2057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair2057 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0319 pair2057 4 61 46 56 0 0 0 0 0 pair_query0319.permutations pair_query2057.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0319 pair2057 319 2057 16 1 4 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0319 pair_query2057 holo_map016 holo_dim1 holo_nums1 entry_holo1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    46 56 61 37 3 0 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query3813 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 46 61 53 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query3143 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 46 56 4 53 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4133 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 56 46 4 37 3 16 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4143 ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_0063 :
    rowColumnCheck integerGrams directData pair0320 63 = true :=
  row_decoded_column integerGrams directData pair0320 pair0063 63 pair_query0063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0063 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair0063 4 62 0 63 0 0 0 0 0 pair_query0320.permutations pair_query0063.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair0063 320 63 80 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0063 holo_map080 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    63 62 4 1 10 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0439 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 63 0 62 84 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query0062 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 0 63 4 84 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4154 ordered_query4225 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 0 4 4 1 29 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217
    ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_0320 :
    rowColumnCheck integerGrams directData pair0320 320 = true :=
  row_decoded_column integerGrams directData pair0320 pair0320 320 pair_query0320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0320 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0320 pair0320 4 62 4 62 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0320.permutations
    pair_query0320.permutations (row_hnum_of_cached_queries integerGrams directData pair0320 pair0320 320 320 80 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0320
    pair_query0320 holo_map080 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 62 62 0 0 4 62 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0330 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 62 4 62 80 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0330 ordered_query0330 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 62 4 80 2 18 18 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4158 ordered_query4158 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 62 4 4 0 0 62 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4216 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4158 (by decide +kernel) )) scalar047_03)

theorem coefficient_0320_0561 :
    rowColumnCheck integerGrams directData pair0320 561 = true :=
  row_decoded_column integerGrams directData pair0320 pair0561 561 pair_query0561.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0561 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0320 pair0561 4 62 8 61 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0320.permutations
    pair_query0561.permutations (row_hnum_of_cached_queries integerGrams directData pair0320 pair0561 320 561 80 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0320 pair_query0561 holo_map080 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8 61 62 64 1 30 39 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0276 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 8 62 16 1 4 5 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0329 ordered_query0598 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 61 4 16 1 15 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4162 ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 61 8 4 64 1 29 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4215 ordered_query0540 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1180 (by decide +kernel) )) scalar030_02)

theorem coefficient_0320_0783 :
    rowColumnCheck integerGrams directData pair0320 783 = true :=
  row_decoded_column integerGrams directData pair0320 pair0783 783 pair_query0783.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0783 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair0783 4 62 12 57 0 0 0 0 0 pair_query0320.permutations pair_query0783.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair0783 320 783 80 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0783 holo_map080 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12
    57 62 68 1 20 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0809 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 57 12 62 20 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0325 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 57 4 20 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4166 ordered_query3823
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 12 4 68 1 19 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4211 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0790 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_0838 :
    rowColumnCheck integerGrams directData pair0320 838 = true :=
  row_decoded_column integerGrams directData pair0320 pair0838 838 pair_query0838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0838 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair0838 4 62 13 58 0 0 0 0 0 pair_query0320.permutations pair_query0838.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair0838 320 838 80 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0838 holo_map080 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13
    58 62 76 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 58 13 62 28 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query0933 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 58 4 28 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4167 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 13 4 76 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4212 ordered_query0875 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_0892 :
    rowColumnCheck integerGrams directData pair0320 892 = true :=
  row_decoded_column integerGrams directData pair0320 pair0892 892 pair_query0892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0892 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair0892 4 62 14 59 0 0 0 0 0 pair_query0320.permutations pair_query0892.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair0892 320 892 80 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0892 holo_map080 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14
    59 62 204 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0282 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 59 14 62 156 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query1000 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 14 59 4 156 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4168 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 14 4 204 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4213 ordered_query0942
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_0945 :
    rowColumnCheck integerGrams directData pair0320 945 = true :=
  row_decoded_column integerGrams directData pair0320 pair0945 945 pair_query0945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0945 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair0945 4 62 15 60 0 0 0 0 0 pair_query0320.permutations pair_query0945.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair0945 320 945 80 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0945 holo_map080 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 15
    60 62 196 2 20 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0283 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 60 15 62 148 3 1 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query1067 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 15 60 4 148 3 12 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4169 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 15 4 196 2 16 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4214 ordered_query1009
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_1285 :
    rowColumnCheck integerGrams directData pair0320 1285 = true :=
  row_decoded_column integerGrams directData pair0320 pair1285 1285 pair_query1285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1285 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair1285 4 62 22 64 0 0 0 0 0 pair_query0320.permutations pair_query1285.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair1285 320 1285 80 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1285 holo_map080 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    22 64 62 70 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query4350 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 22 62 22 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query1536 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 22 64 4 22 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4176 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 64 22 4 70 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4218 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_1573 :
    rowColumnCheck integerGrams directData pair0320 1573 = true :=
  row_decoded_column integerGrams directData pair0320 pair1573 1573 pair_query1573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1573 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair1573 4 62 29 65 0 0 0 0 0 pair_query0320.permutations pair_query1573.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair1573 320 1573 80 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1573 holo_map080 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    29 65 62 102 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query4417 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 29 62 54 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query2005 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 29 65 4 54 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4183 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 65 29 4 102 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4219 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_1812 :
    rowColumnCheck integerGrams directData pair0320 1812 = true :=
  row_decoded_column integerGrams directData pair0320 pair1812 1812 pair_query1812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1812 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair1812 4 62 36 66 0 0 0 0 0 pair_query0320.permutations pair_query1812.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair1812 320 1812 80 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1812 holo_map080 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    36 66 62 100 2 8 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 66 36 62 52 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query2474 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 36 66 4 52 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4190 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 66 36 4 100 2 7 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4220 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_1829 :
    rowColumnCheck integerGrams directData pair0320 1829 = true :=
  row_decoded_column integerGrams directData pair0320 pair1829 1829 pair_query1829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1829 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320
    pair1829 4 62 37 53 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0320.permutations pair_query1829.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0320 pair1829 320 1829 80 2 9 11 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1829
    holo_map080 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 53 62 5 2 1 23 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0305 ordered_query3613 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 53 37 62 85 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0321 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 53 4 85 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4191 ordered_query3555
    mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 53 37 4 5 2 26 10 28 1 1 8754044484232528676503037730
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4207 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) )) scalar047_01)

theorem coefficient_0320_1938 :
    rowColumnCheck integerGrams directData pair0320 1938 = true :=
  row_decoded_column integerGrams directData pair0320 pair1938 1938 pair_query1938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1938 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair1938 4 62 41 52 0 0 0 0 0 pair_query0320.permutations pair_query1938.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair1938 320 1938 80 2 9 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1938 holo_map080 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 52 62 1 1 4 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0185 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 52 41 62 81 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0320 ordered_query2809 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 41 52 4 81 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4195 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 41 4 1 1 35 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4206 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1414 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_1962 :
    rowColumnCheck integerGrams directData pair0320 1962 = true :=
  row_decoded_column integerGrams directData pair0320 pair1962 1962 pair_query1962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1962 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0320 pair1962 4 62 42 51 0 0 0 0 0 pair_query0320.permutations pair_query1962.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0320 pair1962 320 1962 80 2 9 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1962 holo_map080 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    42 51 62 65 2 9 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0310 ordered_query3479 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 42 62 17 1 4 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 51 4 17 1 35 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4196 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1414 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 51 42 4 65 2 26 18 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4205 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_0320_1982 :
    rowColumnCheck integerGrams directData pair0320 1982 = true :=
  row_decoded_column integerGrams directData pair0320 pair1982 1982 pair_query1982.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1982 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0320 pair1982 4 62 43 47 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0320.permutations
    pair_query1982.permutations (row_hnum_of_cached_queries integerGrams directData pair0320 pair1982 320 1982 80 2 9 10 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0320
    pair_query1982 holo_map080 holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 43 47 62 69 2 8 20 28 (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0311 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    47 43 62 21 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0315 ordered_query2943 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 43 47 4 21 2 26 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4197
    ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 43 4 69 2 25 19 28 1 (-1)
    34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query4201 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719
    (by decide +kernel) )) scalar030_00)

theorem coefficient_0321_0062 :
    rowColumnCheck integerGrams directData pair0321 62 = true :=
  row_decoded_column integerGrams directData pair0321 pair0062 62 pair_query0062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0062 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair0062 4 63 0 62 0 0 0 0 0 pair_query0321.permutations pair_query0062.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair0062 321 62 84 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0062 holo_map084 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0
    62 63 4 1 10 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0268 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0429 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 62 0 63 80 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query0063 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0252 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 0 62 4 80 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4221 ordered_query4158 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 0 4 4 1 39 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283
    ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1560 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_0321 :
    rowColumnCheck integerGrams directData pair0321 321 = true :=
  row_decoded_column integerGrams directData pair0321 pair0321 321 pair_query0321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0321 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0321 pair0321 4 63 4 63 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0321.permutations
    pair_query0321.permutations (row_hnum_of_cached_queries integerGrams directData pair0321 pair0321 321 321 84 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0321
    pair_query0321 holo_map084 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 63 63 0 0 4 63 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0331 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 63 4 63 84 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0331 ordered_query0331 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 63 4 84 2 19 19 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query4225 ordered_query4225 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 63 4 4 0 0 63 4 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query4284 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4225 (by decide +kernel) )) scalar047_03)

theorem coefficient_0321_0557 :
    rowColumnCheck integerGrams directData pair0321 557 = true :=
  row_decoded_column integerGrams directData pair0321 pair0557 557 pair_query0557.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0557 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair0557 4 63 8 57 0 0 0 0 0 pair_query0321.permutations pair_query0557.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair0557 321 557 84 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0557 holo_map084 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 8
    57 63 64 1 30 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 57 8 63 20 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0325 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 57 4 20 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4229 ordered_query3823
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 8 4 64 1 19 20 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query4278 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0780 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_0616 :
    rowColumnCheck integerGrams directData pair0321 616 = true :=
  row_decoded_column integerGrams directData pair0321 pair0616 616 pair_query0616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0616 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair0616 4 63 9 58 0 0 0 0 0 pair_query0321.permutations pair_query0616.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair0616 321 616 84 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0616 holo_map084 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 9
    58 63 72 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 58 9 63 28 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0326 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 58 4 28 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4230 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 9 4 72 2 16 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4279 ordered_query0607 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_0674 :
    rowColumnCheck integerGrams directData pair0321 674 = true :=
  row_decoded_column integerGrams directData pair0321 pair0674 674 pair_query0674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0674 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair0674 4 63 10 59 0 0 0 0 0 pair_query0321.permutations pair_query0674.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair0674 321 674 84 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0674 holo_map084 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10
    59 63 200 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0278 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 59 10 63 156 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0327 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 59 4 156 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4231 ordered_query3957 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 10 4 200 2 16 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4280 ordered_query0674
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_0731 :
    rowColumnCheck integerGrams directData pair0321 731 = true :=
  row_decoded_column integerGrams directData pair0321 pair0731 731 pair_query0731.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0731 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair0731 4 63 11 60 0 0 0 0 0 pair_query0321.permutations pair_query0731.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair0731 321 731 84 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0731 holo_map084 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11
    60 63 192 2 24 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0279 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0679 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 60 11 63 148 3 1 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0328 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 11 60 4 148 3 13 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4232 ordered_query4024 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 11 4 192 2 16 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4281 ordered_query0741
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0469 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_0787 :
    rowColumnCheck integerGrams directData pair0321 787 = true :=
  row_decoded_column integerGrams directData pair0321 pair0787 787 pair_query0787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0787 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0321 pair0787 4 63 12 61 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0321.permutations
    pair_query0787.permutations (row_hnum_of_cached_queries integerGrams directData pair0321 pair0787 321 787 84 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0321 pair_query0787 holo_map084 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 61 63 68 1 20 29 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0280 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0829 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 61 12 63 16 1 4 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0329 ordered_query0867 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 61 4 16 1 16 14 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query4233 ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0654 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 61 12 4 68 1 39 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query4282 ordered_query0808 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1590 (by decide +kernel) )) scalar030_02)

theorem coefficient_0321_1240 :
    rowColumnCheck integerGrams directData pair0321 1240 = true :=
  row_decoded_column integerGrams directData pair0321 pair1240 1240 pair_query1240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1240 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair1240 4 63 21 64 0 0 0 0 0 pair_query0321.permutations pair_query1240.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair1240 321 1240 84 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1240 holo_map084 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    21 64 63 66 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query4351 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 21 63 22 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query1470 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 21 64 4 22 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4242 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 64 21 4 66 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4285 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_1535 :
    rowColumnCheck integerGrams directData pair0321 1535 = true :=
  row_decoded_column integerGrams directData pair0321 pair1535 1535 pair_query1535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1535 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair1535 4 63 28 65 0 0 0 0 0 pair_query0321.permutations pair_query1535.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair1535 321 1535 84 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1535 holo_map084 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    28 65 63 98 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query4418 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 28 63 54 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query1939 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 28 65 4 54 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4249 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 65 28 4 98 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4286 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_1781 :
    rowColumnCheck integerGrams directData pair0321 1781 = true :=
  row_decoded_column integerGrams directData pair0321 pair1781 1781 pair_query1781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1781 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair1781 4 63 35 66 0 0 0 0 0 pair_query0321.permutations pair_query1781.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair1781 321 1781 84 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1781 holo_map084 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    35 66 63 96 2 9 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query4485 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0268 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 35 63 52 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query2408 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 35 66 4 52 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4256 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 66 35 4 96 2 7 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4287 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0214 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_1828 :
    rowColumnCheck integerGrams directData pair0321 1828 = true :=
  row_decoded_column integerGrams directData pair0321 pair1828 1828 pair_query1828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1828 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0321 pair1828 4 63 37 52 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0321.permutations
    pair_query1828.permutations (row_hnum_of_cached_queries integerGrams directData pair0321 pair1828 321 1828 84 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0321
    pair_query1828 holo_map084 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 37 52 63 5 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0305 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    52 37 63 81 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0320 ordered_query2542 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 37 52 4 81 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query4258 ordered_query3488 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    52 37 4 5 2 27 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query4273 ordered_query2483 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0766 (by decide +kernel) )) scalar047_00)

theorem coefficient_0321_1939 :
    rowColumnCheck integerGrams directData pair0321 1939 = true :=
  row_decoded_column integerGrams directData pair0321 pair1939 1939 pair_query1939.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1939 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair1939 4 63 41 53 0 0 0 0 0 pair_query0321.permutations pair_query1939.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair1939 321 1939 84 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1939 holo_map084 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 53 63 1 1 4 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 53 41 63 85 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0321 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 53 4 85 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4262 ordered_query3555 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 41 4 1 1 36 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4274 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1454 (by decide +kernel) )) scalar065_10)

theorem coefficient_0321_1958 :
    rowColumnCheck integerGrams directData pair0321 1958 = true :=
  row_decoded_column integerGrams directData pair0321 pair1958 1958 pair_query1958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1958 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321
    pair1958 4 63 42 47 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0321.permutations pair_query1958.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0321 pair1958 321 1958 84 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1958
    holo_map084 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 42 47 63 65 2 9 20 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165
    IntegerQuarticData.mixed2 ordered_query0310 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    47 42 63 21 2 1 22 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0315 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 47 4 21 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query4263
    ordered_query3153 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 47 42 4 65 2 25 18 28 1 (-1)
    (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query4268 ordered_query2818 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0321_1986 :
    rowColumnCheck integerGrams directData pair0321 1986 = true :=
  row_decoded_column integerGrams directData pair0321 pair1986 1986 pair_query1986.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1986 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0321 pair1986 4 63 43 51 0 0 0 0 0 pair_query0321.permutations pair_query1986.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0321 pair1986 321 1986 84 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1986 holo_map084 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    43 51 63 69 2 8 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0311 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 43 63 17 1 4 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 51 4 17 1 36 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4264 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 43 4 69 2 27 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4272 ordered_query2885 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) )) scalar065_10)

theorem coefficient_0322_0322 :
    rowColumnCheck integerGrams directData pair0322 322 = true :=
  row_decoded_column integerGrams directData pair0322 pair0322 322 pair_query0322.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair0322 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0322 pair0322 4 64 4 64 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0322.permutations
    pair_query0322.permutations (row_hnum_of_cached_queries integerGrams directData pair0322 pair0322 322 322 22 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0322
    pair_query0322 holo_map022 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 64 64 0 0 4 64 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0332 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 64 4 64 22 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0332 ordered_query0332 First066Data.first066_mixed_map022
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 4 64 4 22 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4292 ordered_query4292 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 64 4 4 0 0 64 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4352 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4292 (by decide +kernel) )) scalar030_06)

theorem coefficient_0322_0997 :
    rowColumnCheck integerGrams directData pair0322 997 = true :=
  row_decoded_column integerGrams directData pair0322 pair0997 997 pair_query0997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair0997 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0322
    pair0997 4 64 16 61 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0322.permutations pair_query0997.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0322 pair0997 322 997 22 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0322 pair_query0997 holo_map022
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 16 61 64 6 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0284 ordered_query4151 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 16 64 16 1 4 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0329 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 61 4 16 1 17 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4304
    ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 61 16 4 6 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4349 ordered_query1076 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0322_1187 :
    rowColumnCheck integerGrams directData pair0322 1187 = true :=
  row_decoded_column integerGrams directData pair0322 pair1187 1187 pair_query1187.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1187 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0322
    pair1187 4 64 20 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0322.permutations pair_query1187.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0322 pair1187 322 1187 22 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1187 holo_map022
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20 57 64 2 1 4 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0288 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57
    20 64 20 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0325 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20 57 4 20 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query4308 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57
    20 4 2 1 19 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4345 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0774 (by decide +kernel) )) scalar030_03)

theorem coefficient_0322_1239 :
    rowColumnCheck integerGrams directData pair0322 1239 = true :=
  row_decoded_column integerGrams directData pair0322 pair1239 1239 pair_query1239.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1239 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0322 pair1239 4 64 21 63 0 0 0 0 0 pair_query0322.permutations pair_query1239.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0322 pair1239 322 1239 22 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1239 holo_map022 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 21 63
    64 66 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0289 ordered_query4285 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 63 21 64 84 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 63 4 84 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4309 ordered_query4225 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 63 21 4 66 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4351 ordered_query1411 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0322_1283 :
    rowColumnCheck integerGrams directData pair0322 1283 = true :=
  row_decoded_column integerGrams directData pair0322 pair1283 1283 pair_query1283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1283 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0322 pair1283 4 64 22 62 0 0 0 0 0 pair_query0322.permutations pair_query1283.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0322 pair1283 322 1283 22 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1283 holo_map022 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 22 62
    64 70 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0290 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 62 22 64 80 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query1538 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 22 62 4 80 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4310 ordered_query4158 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 62 22 4 70 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4350 ordered_query1478 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0322_1497 :
    rowColumnCheck integerGrams directData pair0322 1497 = true :=
  row_decoded_column integerGrams directData pair0322 pair1497 1497 pair_query1497.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1497 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0322 pair1497 4 64 27 66 0 0 0 0 0 pair_query0322.permutations pair_query1497.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0322 pair1497 322 1497 22 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1497 holo_map022 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 66
    64 34 1 4 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 27 64 52 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query1873 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 27 66 4 52 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4315 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 66 27 4 34 1 29 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4354 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1174 (by decide +kernel) )) scalar065_10)

theorem coefficient_0322_1748 :
    rowColumnCheck integerGrams directData pair0322 1748 = true :=
  row_decoded_column integerGrams directData pair0322 pair1748 1748 pair_query1748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1748 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0322 pair1748 4 64 34 65 0 0 0 0 0 pair_query0322.permutations pair_query1748.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0322 pair1748 322 1748 22 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1748 holo_map022 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 65
    64 32 1 4 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 34 64 54 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query2342 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 34 65 4 54 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4322 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 34 4 32 1 39 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1574 (by decide +kernel) )) scalar065_10)

theorem coefficient_0322_1940 :
    rowColumnCheck integerGrams directData pair0322 1940 = true :=
  row_decoded_column integerGrams directData pair0322 pair1940 1940 pair_query1940.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1940 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0322 pair1940 4 64 41 54 0 0 0 0 0 pair_query0322.permutations pair_query1940.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0322 pair1940 322 1940 22 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1940 holo_map022 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    54 64 1 1 4 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0187 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 54 41 64 23 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0322 ordered_query2811 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 41 54 4 23 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4329 ordered_query3622 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 41 4 1 1 37 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4342 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) )) scalar065_10)

theorem coefficient_0322_2009 :
    rowColumnCheck integerGrams directData pair0322 2009 = true :=
  row_decoded_column integerGrams directData pair0322 pair2009 2009 pair_query2009.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair2009 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0322 pair2009 4 64 44 51 0 0 0 0 0 pair_query0322.permutations pair_query2009.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0322 pair2009 322 2009 22 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0322 pair_query2009 holo_map022 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 44
    51 64 7 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0312 ordered_query3481 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 51 44 64 17 1 4 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 51 4 17 1 37 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4332 ordered_query3421 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 51 44 4 7 3 17 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4339
    ordered_query2952 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0323_0323 :
    rowColumnCheck integerGrams directData pair0323 323 = true :=
  row_decoded_column integerGrams directData pair0323 pair0323 323 pair_query0323.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair0323 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0323 pair0323 4 65 4 65 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0323.permutations
    pair_query0323.permutations (row_hnum_of_cached_queries integerGrams directData pair0323 pair0323 323 323 54 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0323
    pair_query0323 holo_map054 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 65 65 0 0 4 65 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0333 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 65 4 65 54 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0333 ordered_query0333 First066Data.first066_mixed_map054
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 4 65 4 54 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4359 ordered_query4359 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 65 4 4 0 0 65 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4420 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4359 (by decide +kernel) )) scalar030_06)

theorem coefficient_0323_1196 :
    rowColumnCheck integerGrams directData pair0323 1196 = true :=
  row_decoded_column integerGrams directData pair0323 pair1196 1196 pair_query1196.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1196 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0323 pair1196 4 65 20 66 0 0 0 0 0 pair_query0323.permutations pair_query1196.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0323 pair1196 323 1196 54 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1196 holo_map054 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20
    66 65 2 1 4 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 66 20 65 52 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0334 ordered_query1405 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 20 66 4 52 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4375 ordered_query4426
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 20 4 2 1 29 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4421 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1174 (by decide +kernel) )) scalar065_10)

theorem coefficient_0323_1326 :
    rowColumnCheck integerGrams directData pair0323 1326 = true :=
  row_decoded_column integerGrams directData pair0323 pair1326 1326 pair_query1326.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1326 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0323
    pair1326 4 65 23 61 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0323.permutations pair_query1326.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0323 pair1326 323 1326 54 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1326 holo_map054
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 23 61 65 38 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0291 ordered_query4152 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61 23 65 16 1 4 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0329 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 61 4 16 1 18 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4378
    ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 61 23 4 38 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4416 ordered_query1545 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0323_1488 :
    rowColumnCheck integerGrams directData pair0323 1488 = true :=
  row_decoded_column integerGrams directData pair0323 pair1488 1488 pair_query1488.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1488 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0323
    pair1488 4 65 27 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0323.permutations pair_query1488.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0323 pair1488 323 1488 54 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1488 holo_map054
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27 57 65 34 1 4 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0295 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57
    27 65 20 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0325 ordered_query1874 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27 57 4 20 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query4382 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57
    27 4 34 1 19 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4412 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0774 (by decide +kernel) )) scalar030_03)

theorem coefficient_0323_1533 :
    rowColumnCheck integerGrams directData pair0323 1533 = true :=
  row_decoded_column integerGrams directData pair0323 pair1533 1533 pair_query1533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1533 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0323 pair1533 4 65 28 63 0 0 0 0 0 pair_query0323.permutations pair_query1533.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0323 pair1533 323 1533 54 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1533 holo_map054 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 28 63
    65 98 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0296 ordered_query4286 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 63 28 65 84 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 63 4 84 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4383 ordered_query4225 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 63 28 4 98 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4418 ordered_query1880 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0323_1570 :
    rowColumnCheck integerGrams directData pair0323 1570 = true :=
  row_decoded_column integerGrams directData pair0323 pair1570 1570 pair_query1570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1570 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0323 pair1570 4 65 29 62 0 0 0 0 0 pair_query0323.permutations pair_query1570.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0323 pair1570 323 1570 54 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1570 holo_map054 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 29 62
    65 102 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0297 ordered_query4219 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 62 29 65 80 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query2008 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 29 62 4 80 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4384 ordered_query4158 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 62 29 4 102 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4417 ordered_query1947 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0323_1747 :
    rowColumnCheck integerGrams directData pair0323 1747 = true :=
  row_decoded_column integerGrams directData pair0323 pair1747 1747 pair_query1747.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1747 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0323 pair1747 4 65 34 64 0 0 0 0 0 pair_query0323.permutations pair_query1747.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0323 pair1747 323 1747 54 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1747 holo_map054 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34
    64 65 32 1 4 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0302 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 34 65 22 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query2343 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 34 64 4 22 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4389 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 34 4 32 1 29 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1174 (by decide +kernel) )) scalar065_10)

theorem coefficient_0323_1941 :
    rowColumnCheck integerGrams directData pair0323 1941 = true :=
  row_decoded_column integerGrams directData pair0323 pair1941 1941 pair_query1941.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1941 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0323 pair1941 4 65 41 55 0 0 0 0 0 pair_query0323.permutations pair_query1941.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0323 pair1941 323 1941 54 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1941 holo_map054 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    55 65 1 1 4 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0188 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 55 41 65 55 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0323 ordered_query2812 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 41 55 4 55 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4396 ordered_query3689 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 41 4 1 1 38 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4410 ordered_query2751
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1534 (by decide +kernel) )) scalar065_10)

theorem coefficient_0323_2031 :
    rowColumnCheck integerGrams directData pair0323 2031 = true :=
  row_decoded_column integerGrams directData pair0323 pair2031 2031 pair_query2031.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair2031 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0323 pair2031 4 65 45 51 0 0 0 0 0 pair_query0323.permutations pair_query2031.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0323 pair2031 323 2031 54 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0323 pair_query2031 holo_map054 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 45
    51 65 39 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0313 ordered_query3482 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 51 45 65 17 1 4 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 51 4 17 1 38 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4400 ordered_query3421 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 51 45 4 39 3 17 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4406
    ordered_query3019 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0324_0324 :
    rowColumnCheck integerGrams directData pair0324 324 = true :=
  row_decoded_column integerGrams directData pair0324 pair0324 324 pair_query0324.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair0324 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0324 pair0324 4 66 4 66 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0324.permutations
    pair_query0324.permutations (row_hnum_of_cached_queries integerGrams directData pair0324 pair0324 324 324 52 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0324
    pair_query0324 holo_map052 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 66 66 0 0 4 66 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0272 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0334 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 4 66 4 66 52 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0334 ordered_query0334 First066Data.first066_mixed_map052
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 4 66 4 52 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4426 ordered_query4426 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 66 4 4 0 0 66 4 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4488 ordered_query0272
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4426 (by decide +kernel) )) scalar030_06)

theorem coefficient_0324_1195 :
    rowColumnCheck integerGrams directData pair0324 1195 = true :=
  row_decoded_column integerGrams directData pair0324 pair1195 1195 pair_query1195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1195 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0324 pair1195 4 66 20 65 0 0 0 0 0 pair_query0324.permutations pair_query1195.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0324 pair1195 324 1195 52 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1195 holo_map052 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 20
    65 66 2 1 4 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0288 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 65 20 66 54 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0333 ordered_query1406 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 20 65 4 54 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4442 ordered_query4359
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 65 20 4 2 1 39 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4487 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1574 (by decide +kernel) )) scalar065_10)

theorem coefficient_0324_1495 :
    rowColumnCheck integerGrams directData pair0324 1495 = true :=
  row_decoded_column integerGrams directData pair0324 pair1495 1495 pair_query1495.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1495 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0324 pair1495 4 66 27 64 0 0 0 0 0 pair_query0324.permutations pair_query1495.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0324 pair1495 324 1495 52 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1495 holo_map052 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 27
    64 66 34 1 4 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0295 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 64 27 66 22 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0332 ordered_query1875 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 27 64 4 22 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4449 ordered_query4292
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 27 4 34 1 39 14 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4486 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1574 (by decide +kernel) )) scalar065_10)

theorem coefficient_0324_1606 :
    rowColumnCheck integerGrams directData pair0324 1606 = true :=
  row_decoded_column integerGrams directData pair0324 pair1606 1606 pair_query1606.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1606 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0324
    pair1606 4 66 30 61 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0324.permutations pair_query1606.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0324 pair1606 324 1606 52 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1606 holo_map052
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 30 61 66 36 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0298 ordered_query4153 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 61
    30 66 16 1 4 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0329 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 61 4 16 1 19 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query4452 ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0774 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 61 30 4 36 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4483 ordered_query2014 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) )) scalar030_04)

theorem coefficient_0324_1740 :
    rowColumnCheck integerGrams directData pair0324 1740 = true :=
  row_decoded_column integerGrams directData pair0324 pair1740 1740 pair_query1740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1740 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0324
    pair1740 4 66 34 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0324.permutations pair_query1740.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0324 pair1740 324 1740 52 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1740 holo_map052
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 34 57 66 32 1 4 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0302 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 57
    34 66 20 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0325 ordered_query2344 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 34 57 4 20 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query4456 ordered_query3823 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 57
    34 4 32 1 19 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4479 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0774 (by decide +kernel) )) scalar030_03)

theorem coefficient_0324_1778 :
    rowColumnCheck integerGrams directData pair0324 1778 = true :=
  row_decoded_column integerGrams directData pair0324 pair1778 1778 pair_query1778.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1778 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0324 pair1778 4 66 35 63 0 0 0 0 0 pair_query0324.permutations pair_query1778.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0324 pair1778 324 1778 52 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1778 holo_map052 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 35 63
    66 96 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0303 ordered_query4287 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 63 35 66 84 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0331 ordered_query2411 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 35 63 4 84 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4457 ordered_query4225
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 63 35 4 96 2 16 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4485 ordered_query2349 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0324_1808 :
    rowColumnCheck integerGrams directData pair0324 1808 = true :=
  row_decoded_column integerGrams directData pair0324 pair1808 1808 pair_query1808.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1808 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0324 pair1808 4 66 36 62 0 0 0 0 0 pair_query0324.permutations pair_query1808.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0324 pair1808 324 1808 52 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1808 holo_map052 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 36 62
    66 100 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0304 ordered_query4220 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 62 36 66 80 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0330 ordered_query2478 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 36 62 4 80 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4458 ordered_query4158
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 62 36 4 100 2 16 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4484 ordered_query2416 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0324_1942 :
    rowColumnCheck integerGrams directData pair0324 1942 = true :=
  row_decoded_column integerGrams directData pair0324 pair1942 1942 pair_query1942.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1942 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0324 pair1942 4 66 41 56 0 0 0 0 0 pair_query0324.permutations pair_query1942.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0324 pair1942 324 1942 52 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1942 holo_map052 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 41
    56 66 1 1 4 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0309 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 56 41 66 53 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0324 ordered_query2813 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 41 56 4 53 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4463 ordered_query3756
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 41 4 1 1 39 14 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1574 (by decide +kernel) )) scalar065_10)

theorem coefficient_0324_2052 :
    rowColumnCheck integerGrams directData pair0324 2052 = true :=
  row_decoded_column integerGrams directData pair0324 pair2052 2052 pair_query2052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair2052 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0324 pair2052 4 66 46 51 0 0 0 0 0 pair_query0324.permutations pair_query2052.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0324 pair2052 324 2052 52 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0324 pair_query2052 holo_map052 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 46
    51 66 37 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0314 ordered_query3483 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 51 46 66 17 1 4 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0319 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 51 4 17 1 39 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4468 ordered_query3421
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1574 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 51 46 4 37 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4473 ordered_query3086 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
