/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch008.coefficient_0104_0542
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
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

theorem coefficient_0104_0542 :
    rowColumnCheck integerGrams directData pair0104 542 = true :=
  row_decoded_column integerGrams directData pair0104 pair0542 542 pair_query0542.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair0542 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104
    pair0542 1 38 8 42 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0104.permutations pair_query0542.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0104 pair0542 104 542 1 1 1 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0104 pair_query0542 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 42 38 76 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0075 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 42 8 38 77 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0109 ordered_query0574 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 38 8 42 1 77 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2554 ordered_query2815 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 8 1 76 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2588 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0104_0769 :
    rowColumnCheck integerGrams directData pair0104 769 = true :=
  row_decoded_column integerGrams directData pair0104 pair0769 769 pair_query0769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair0769 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104
    pair0769 1 38 12 43 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0104.permutations pair_query0769.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0104 pair0769 104 769 1 1 1 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0104 pair_query0769 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 12 43 38 72 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0079 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 43 12 38 73 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0110 ordered_query0842 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 38 12 43 1 73 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2558 ordered_query2882 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 43 12 1 72 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2589 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0104_0980 :
    rowColumnCheck integerGrams directData pair0104 980 = true :=
  row_decoded_column integerGrams directData pair0104 pair0980 980 pair_query0980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair0980 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104
    pair0980 1 38 16 44 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0104.permutations pair_query0980.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0104 pair0980 104 980 1 1 1 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0104 pair_query0980 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 16 44 38 10 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0083 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 44 16 38 11 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0111 ordered_query1110 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 38 16 44 1 11 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2562 ordered_query2949 mixed_map011
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 16 1 10 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2590 ordered_query1073 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0104_1310 :
    rowColumnCheck integerGrams directData pair0104 1310 = true :=
  row_decoded_column integerGrams directData pair0104 pair1310 1310 pair_query1310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair1310 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104
    pair1310 1 38 23 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0104.permutations pair_query1310.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0104 pair1310 104 1310 1 1 1 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0104 pair_query1310 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 23 45 38 42 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0090 ordered_query3053 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 45 23 38 43 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0112 ordered_query1579 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 38 23 45 1 43 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2569 ordered_query3016 mixed_map043
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 45 23 1 42 2 5 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2591 ordered_query1542 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0104_1591 :
    rowColumnCheck integerGrams directData pair0104 1591 = true :=
  row_decoded_column integerGrams directData pair0104 pair1591 1591 pair_query1591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair1591 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104
    pair1591 1 38 30 46 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0104.permutations pair_query1591.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0104 pair1591 104 1591 1 1 1 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0104 pair_query1591 holo_map001
    holo_dim1 holo_nums1 entry_holo1_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 30 46 38 40 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0097 ordered_query3120 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 46
    30 38 41 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0113 ordered_query2048 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 30 46 1 41 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2576 ordered_query3083 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 46
    30 1 40 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2592 ordered_query2011 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_0104_2078 :
    rowColumnCheck integerGrams directData pair0104 2078 = true :=
  row_decoded_column integerGrams directData pair0104 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2078 1 38 47 57 0 0 0 0 0 pair_query0104.permutations pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2078 104 2078 1 1 1 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47
    57 38 25 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0114 ordered_query3857 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 57 47 38 24 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0124 ordered_query3187 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 47 57 1 24 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2593 ordered_query3820
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 57 47 1 25 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2603 ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2098 :
    rowColumnCheck integerGrams directData pair0104 2098 = true :=
  row_decoded_column integerGrams directData pair0104 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2098 1 38 48 58 0 0 0 0 0 pair_query0104.permutations pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2098 104 2098 1 1 1 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48
    58 38 17 1 1 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query3924 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 58 48 38 16 1 1 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3254 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 48 58 1 16 1 31 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2594 ordered_query3887
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 58 48 1 17 1 21 11 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2604 ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0851 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2117 :
    rowColumnCheck integerGrams directData pair0104 2117 = true :=
  row_decoded_column integerGrams directData pair0104 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2117 1 38 49 59 0 0 0 0 0 pair_query0104.permutations pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2117 104 2117 1 1 1 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 49
    59 38 145 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query3991 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 59 49 38 144 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query3321 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 49 59 1 144 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2595 ordered_query3954
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 59 49 1 145 2 23 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2605 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2135 :
    rowColumnCheck integerGrams directData pair0104 2135 = true :=
  row_decoded_column integerGrams directData pair0104 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2135 1 38 50 60 0 0 0 0 0 pair_query0104.permutations pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2135 104 2135 1 1 1 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 50
    60 38 153 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query4058 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 60 50 38 152 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query3388 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 50 60 1 152 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2596 ordered_query4021
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 60 50 1 153 2 22 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2606 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2152 :
    rowColumnCheck integerGrams directData pair0104 2152 = true :=
  row_decoded_column integerGrams directData pair0104 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2152 1 38 51 61 0 0 0 0 0 pair_query0104.permutations pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2152 104 2152 1 1 1 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 51
    61 38 29 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query4125 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 61 51 38 28 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query3455 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 51 61 1 28 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2597 ordered_query4088 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 61 51 1 29 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2607 ordered_query3418 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2168 :
    rowColumnCheck integerGrams directData pair0104 2168 = true :=
  row_decoded_column integerGrams directData pair0104 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2168 1 38 52 62 0 0 0 0 0 pair_query0104.permutations pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2168 104 2168 1 1 1 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 52
    62 38 93 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query4192 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 62 52 38 92 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0129 ordered_query3522 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 52 62 1 92 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2598 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 62 52 1 93 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2608 ordered_query3485 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2183 :
    rowColumnCheck integerGrams directData pair0104 2183 = true :=
  row_decoded_column integerGrams directData pair0104 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2183 1 38 53 63 0 0 0 0 0 pair_query0104.permutations pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2183 104 2183 1 1 1 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 53
    63 38 89 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query4259 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 63 53 38 88 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0130 ordered_query3589 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 53 63 1 88 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2599 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 63 53 1 89 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2609 ordered_query3552 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2197 :
    rowColumnCheck integerGrams directData pair0104 2197 = true :=
  row_decoded_column integerGrams directData pair0104 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2197 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2197 1 38 54 64 0 0 0 0 0 pair_query0104.permutations pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2197 104 2197 1 1 1 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 54
    64 38 27 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0121 ordered_query4326 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 64 54 38 26 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0131 ordered_query3656 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 54 64 1 26 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2600 ordered_query4289
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 64 54 1 27 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2610 ordered_query3619 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2210 :
    rowColumnCheck integerGrams directData pair0104 2210 = true :=
  row_decoded_column integerGrams directData pair0104 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2210 1 38 55 65 0 0 0 0 0 pair_query0104.permutations pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2210 104 2210 1 1 1 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 55
    65 38 59 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0122 ordered_query4393 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 65 55 38 58 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0132 ordered_query3723 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 55 65 1 58 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2601 ordered_query4356
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 65 55 1 59 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2611 ordered_query3686 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0104_2222 :
    rowColumnCheck integerGrams directData pair0104 2222 = true :=
  row_decoded_column integerGrams directData pair0104 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0104 pair2222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0104 pair2222 1 38 56 66 0 0 0 0 0 pair_query0104.permutations pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0104 pair2222 104 2222 1 1 1 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0104 pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 56
    66 38 57 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0123 ordered_query4460 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 66 56 38 56 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0133 ordered_query3790 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 56 66 1 56 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2602 ordered_query4423
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 66 56 1 57 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2612 ordered_query3753 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_0040 :
    rowColumnCheck integerGrams directData pair0105 40 = true :=
  row_decoded_column integerGrams directData pair0105 pair0040 40 pair_query0040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair0040 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair0040 1 39 0 40 0 0 0 0 0 pair_query0105.permutations pair_query0040.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair0040 105 40 129 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query0040 holo_map129 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0
    40 39 8 1 10 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0437 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 40 0 39 137 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0107 ordered_query0039 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 0 40 1 137 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2613 ordered_query2681 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 0 1 8 1 27 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2653 ordered_query0001 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1080 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_0105 :
    rowColumnCheck integerGrams directData pair0105 105 = true :=
  row_decoded_column integerGrams directData pair0105 pair0105 105 pair_query0105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair0105 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0105 pair0105 1 39 1 39 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0105.permutations
    pair_query0105.permutations (row_hnum_of_cached_queries integerGrams directData pair0105 pair0105 105 105 129 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0105
    pair_query0105 holo_map129 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 39 39 0 0 1 39 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0106 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 39 1 39 129 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0106 ordered_query0106 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 1 39 1 129 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2614 ordered_query2614 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    39 1 1 0 0 39 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2652 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2614 (by decide +kernel) )) scalar047_03)

theorem coefficient_0105_0169 :
    rowColumnCheck integerGrams directData pair0105 169 = true :=
  row_decoded_column integerGrams directData pair0105 pair0169 169 pair_query0169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair0169 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0105 pair0169 1 39 2 38 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0105.permutations
    pair_query0169.permutations (row_hnum_of_cached_queries integerGrams directData pair0105 pair0169 105 169 129 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0105 pair_query0169 holo_map129 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 38 39 128 1 30 37 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0069 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1237 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 38 2 39 1 1 1 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0105 ordered_query0173 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 2 38 1 1 1 12 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2615 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0491 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 39 38 2 1 128 1 27 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2651 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1100 (by decide +kernel) )) scalar030_02)

theorem coefficient_0105_0232 :
    rowColumnCheck integerGrams directData pair0105 232 = true :=
  row_decoded_column integerGrams directData pair0105 pair0232 232 pair_query0232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair0232 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair0232 1 39 3 37 0 0 0 0 0 pair_query0105.permutations pair_query0232.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair0232 105 232 129 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query0232 holo_map129 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3
    37 39 136 1 20 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0070 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0807 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 37 3 39 9 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0104 ordered_query0240 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 3 37 1 9 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2616 ordered_query2480 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 3 1 136 1 17 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2650 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_0482 :
    rowColumnCheck integerGrams directData pair0105 482 = true :=
  row_decoded_column integerGrams directData pair0105 pair0482 482 pair_query0482.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair0482 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair0482 1 39 7 41 0 0 0 0 0 pair_query0105.permutations pair_query0482.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair0482 105 482 129 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query0482 holo_map129 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7
    41 39 140 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 41 7 39 13 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query0508 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 7 41 1 13 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2620 ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 7 1 140 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2654 ordered_query0470 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_0713 :
    rowColumnCheck integerGrams directData pair0105 713 = true :=
  row_decoded_column integerGrams directData pair0105 pair0713 713 pair_query0713.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair0713 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair0713 1 39 11 42 0 0 0 0 0 pair_query0105.permutations pair_query0713.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair0713 105 713 129 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query0713 holo_map129 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    11 42 39 204 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 42 11 39 77 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query0776 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 11 42 1 77 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2624 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 11 1 204 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0738 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_0928 :
    rowColumnCheck integerGrams directData pair0105 928 = true :=
  row_decoded_column integerGrams directData pair0105 pair0928 928 pair_query0928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair0928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair0928 1 39 15 43 0 0 0 0 0 pair_query0105.permutations pair_query0928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair0928 105 928 129 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query0928 holo_map129 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    15 43 39 200 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 43 15 39 73 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query1044 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 15 43 1 73 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2628 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 15 1 200 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2656 ordered_query1006 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_1127 :
    rowColumnCheck integerGrams directData pair0105 1127 = true :=
  row_decoded_column integerGrams directData pair0105 pair1127 1127 pair_query1127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair1127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair1127 1 39 19 44 0 0 0 0 0 pair_query0105.permutations pair_query1127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair1127 105 1127 129 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query1127 holo_map129 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    19 44 39 138 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0086 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 44 19 39 11 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0111 ordered_query1312 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 19 44 1 11 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2632 ordered_query2949 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 19 1 138 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2657 ordered_query1274 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_1436 :
    rowColumnCheck integerGrams directData pair0105 1436 = true :=
  row_decoded_column integerGrams directData pair0105 pair1436 1436 pair_query1436.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair1436 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair1436 1 39 26 45 0 0 0 0 0 pair_query0105.permutations pair_query1436.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair1436 105 1436 129 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query1436 holo_map129 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    26 45 39 170 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0093 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 45 26 39 43 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0112 ordered_query1781 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 26 45 1 43 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2639 ordered_query3016 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 26 1 170 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2658 ordered_query1743 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_1696 :
    rowColumnCheck integerGrams directData pair0105 1696 = true :=
  row_decoded_column integerGrams directData pair0105 pair1696 1696 pair_query1696.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair1696 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair1696 1 39 33 46 0 0 0 0 0 pair_query0105.permutations pair_query1696.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair1696 105 1696 129 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query1696 holo_map129 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    33 46 39 168 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0100 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 46 33 39 41 3 0 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0113 ordered_query2250 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 33 46 1 41 3 9 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2646 ordered_query3083
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 46 33 1 168 2 5 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2659 ordered_query2212 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_2081 :
    rowColumnCheck integerGrams directData pair0105 2081 = true :=
  row_decoded_column integerGrams directData pair0105 pair2081 2081 pair_query2081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair2081 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105
    pair2081 1 39 47 60 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0105.permutations pair_query2081.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0105 pair2081 105 2081 129 2 9 10 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0105 pair_query2081 holo_map129
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47 60 39 25 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0114 ordered_query4059 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 60 47 39 152 2 8 20 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0127 ordered_query3188 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 47 60 1 152 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2660
    ordered_query4021 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 60 47 1 25 2 22 10 28
    (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2673 ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0105_2099 :
    rowColumnCheck integerGrams directData pair0105 2099 = true :=
  row_decoded_column integerGrams directData pair0105 pair2099 2099 pair_query2099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair2099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair2099 1 39 48 59 0 0 0 0 0 pair_query0105.permutations pair_query2099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair2099 105 2099 129 2 9 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query2099 holo_map129 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 1 48 59 39 17 1 1 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query3992 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0072
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 59 48 39 144 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query3255 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 48 59 1 144 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2661 ordered_query3954 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 59
    48 1 17 1 22 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2672 ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_0105_2116 :
    rowColumnCheck integerGrams directData pair0105 2116 = true :=
  row_decoded_column integerGrams directData pair0105 pair2116 2116 pair_query2116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair2116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0105 pair2116 1 39 49 58 0 0 0 0 0 pair_query0105.permutations pair_query2116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0105 pair2116 105 2116 129 2 9 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0105 pair_query2116 holo_map129 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 1 49 58 39 145 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query3925 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 58 49 39 16 1 1 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3322 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 49 58 1 16 1 32 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2662 ordered_query3887
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 58 49 1 145 2 22 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2671 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0105_2132 :
    rowColumnCheck integerGrams directData pair0105 2132 = true :=
  row_decoded_column integerGrams directData pair0105 pair2132 2132 pair_query2132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0105 pair2132 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0105 pair2132 1 39 50 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0105.permutations
    pair_query2132.permutations (row_hnum_of_cached_queries integerGrams directData pair0105 pair2132 105 2132 129 2 9 11 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0105
    pair_query2132 holo_map129 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 50 57 39 153 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0117 ordered_query3858 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 57 50 39 24 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0124 ordered_query3389
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 50 57 1 24 2 26 10 28 (-1) 1
    8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2663 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 57 50 1 153 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
    ordered_query2670 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0106_0039 :
    rowColumnCheck integerGrams directData pair0106 39 = true :=
  row_decoded_column integerGrams directData pair0106 pair0039 39 pair_query0039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair0039 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair0039 1 40 0 39 0 0 0 0 0 pair_query0106.permutations pair_query0039.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair0039 106 39 137 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query0039 holo_map137 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0
    39 40 8 1 10 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0427 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 39 0 40 129 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 0 39 1 129 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2680 ordered_query2614 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 0 1 8 1 37 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2719 ordered_query0001 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1480 (by decide +kernel) )) scalar065_10)

theorem coefficient_0106_0106 :
    rowColumnCheck integerGrams directData pair0106 106 = true :=
  row_decoded_column integerGrams directData pair0106 pair0106 106 pair_query0106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair0106 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0106 pair0106 1 40 1 40 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0106.permutations
    pair_query0106.permutations (row_hnum_of_cached_queries integerGrams directData pair0106 pair0106 106 106 137 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0106
    pair_query0106 holo_map137 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 40 40 0 0 1 40 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0107 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 40 1 40 137 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0107 ordered_query0107 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 1 40 1 137 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2681 ordered_query2681 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    40 1 1 0 0 40 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2720 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2681 (by decide +kernel) )) scalar047_03)

theorem coefficient_0106_0168 :
    rowColumnCheck integerGrams directData pair0106 168 = true :=
  row_decoded_column integerGrams directData pair0106 pair0168 168 pair_query0168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair0168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair0168 1 40 2 37 0 0 0 0 0 pair_query0106.permutations pair_query0168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair0168 106 168 137 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query0168 holo_map137 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2
    37 40 128 1 30 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1207 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 37 2 40 9 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0104 ordered_query0174 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 2 37 1 9 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2682 ordered_query2480 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 2 1 128 1 17 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2717 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_0106_0233 :
    rowColumnCheck integerGrams directData pair0106 233 = true :=
  row_decoded_column integerGrams directData pair0106 pair0233 233 pair_query0233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair0233 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0106 pair0233 1 40 3 38 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0106.permutations
    pair_query0233.permutations (row_hnum_of_cached_queries integerGrams directData pair0106 pair0233 106 233 137 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0106 pair_query0233 holo_map137 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 38 40 136 1 20 27 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0070 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0827 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 38 3 40 1 1 1 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0105 ordered_query0241 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 38 1 1 1 13 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2683 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 38 3 1 136 1 37 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2718 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1510 (by decide +kernel) )) scalar030_02)

theorem coefficient_0106_0422 :
    rowColumnCheck integerGrams directData pair0106 422 = true :=
  row_decoded_column integerGrams directData pair0106 pair0422 422 pair_query0422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair0422 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair0422 1 40 6 41 0 0 0 0 0 pair_query0106.permutations pair_query0422.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair0422 106 422 137 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query0422 holo_map137 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6
    41 40 132 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 41 6 40 13 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query0442 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 6 41 1 13 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2686 ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 6 1 132 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0403 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0106_0657 :
    rowColumnCheck integerGrams directData pair0106 657 = true :=
  row_decoded_column integerGrams directData pair0106 pair0657 657 pair_query0657.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair0657 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair0657 1 40 10 42 0 0 0 0 0 pair_query0106.permutations pair_query0657.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair0657 106 657 137 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query0657 holo_map137 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    10 42 40 196 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 42 10 40 77 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query0710 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 10 42 1 77 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2690 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 10 1 196 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0671 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0106_0876 :
    rowColumnCheck integerGrams directData pair0106 876 = true :=
  row_decoded_column integerGrams directData pair0106 pair0876 876 pair_query0876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair0876 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair0876 1 40 14 43 0 0 0 0 0 pair_query0106.permutations pair_query0876.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair0876 106 876 137 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query0876 holo_map137 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    14 43 40 192 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 43 14 40 73 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query0978 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 14 43 1 73 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2694 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 14 1 192 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0939 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0106_1079 :
    rowColumnCheck integerGrams directData pair0106 1079 = true :=
  row_decoded_column integerGrams directData pair0106 pair1079 1079 pair_query1079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair1079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair1079 1 40 18 44 0 0 0 0 0 pair_query0106.permutations pair_query1079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair1079 106 1079 137 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query1079 holo_map137 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    18 44 40 130 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 44 18 40 11 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0111 ordered_query1246 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 18 44 1 11 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2698 ordered_query2949 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44 18 1 130 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2724 ordered_query1207 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0106_1395 :
    rowColumnCheck integerGrams directData pair0106 1395 = true :=
  row_decoded_column integerGrams directData pair0106 pair1395 1395 pair_query1395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair1395 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair1395 1 40 25 45 0 0 0 0 0 pair_query0106.permutations pair_query1395.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair1395 106 1395 137 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query1395 holo_map137 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    25 45 40 162 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0092 ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 45 25 40 43 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0112 ordered_query1715 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 25 45 1 43 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2705 ordered_query3016 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45 25 1 162 2 5 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2725 ordered_query1676 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0106_1662 :
    rowColumnCheck integerGrams directData pair0106 1662 = true :=
  row_decoded_column integerGrams directData pair0106 pair1662 1662 pair_query1662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair1662 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair1662 1 40 32 46 0 0 0 0 0 pair_query0106.permutations pair_query1662.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair1662 106 1662 137 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query1662 holo_map137 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    32 46 40 160 2 9 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0099 ordered_query3122 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0266 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 1 46 32 40 41 3 0 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0113 ordered_query2184 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 32 46 1 41 3 10 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2712 ordered_query3083
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 46 32 1 160 2 5 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2726 ordered_query2145 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0158 (by decide +kernel) )) scalar065_10)

theorem coefficient_0106_2080 :
    rowColumnCheck integerGrams directData pair0106 2080 = true :=
  row_decoded_column integerGrams directData pair0106 pair2080 2080 pair_query2080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair2080 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0106 pair2080 1 40 47 59 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0106.permutations
    pair_query2080.permutations (row_hnum_of_cached_queries integerGrams directData pair0106 pair2080 106 2080 137 2 8 10 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0106
    pair_query2080 holo_map137 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47 59 40 25 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0114 ordered_query3993 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    59 47 40 144 2 9 20 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0126 ordered_query3189 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 47 59 1 144 2 25 18 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2727 ordered_query3954 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0718 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 59 47 1 25 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2739 ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0106_2100 :
    rowColumnCheck integerGrams directData pair0106 2100 = true :=
  row_decoded_column integerGrams directData pair0106 pair2100 2100 pair_query2100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair2100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair2100 1 40 48 60 0 0 0 0 0 pair_query0106.permutations pair_query2100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair2100 106 2100 137 2 8 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query2100 holo_map137 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 1 48 60 40 17 1 1 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0073
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 60 48 40 152 2 8 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query3256 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 48 60 1 152 2 27 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2728 ordered_query4021 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60
    48 1 17 1 23 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2740 ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0931 (by decide +kernel) ))
    scalar065_10)

theorem coefficient_0106_2115 :
    rowColumnCheck integerGrams directData pair0106 2115 = true :=
  row_decoded_column integerGrams directData pair0106 pair2115 2115 pair_query2115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair2115 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106
    pair2115 1 40 49 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0106.permutations pair_query2115.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0106 pair2115 106 2115 137 2 8 11 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0106 pair_query2115 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 49 57 40 145 2 9 24 28 (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0116 ordered_query3859 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57 49 40 24 2 1 22 28 1
    (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0124 ordered_query3323 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 49 57 1 24 2 27 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2729
    ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 57 49 1 145 2 21 18
    28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2737 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0606
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0106_2133 :
    rowColumnCheck integerGrams directData pair0106 2133 = true :=
  row_decoded_column integerGrams directData pair0106 pair2133 2133 pair_query2133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0106 pair2133 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0106 pair2133 1 40 50 58 0 0 0 0 0 pair_query0106.permutations pair_query2133.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0106 pair2133 106 2133 137 2 8 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0106 pair_query2133 holo_map137 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 1 50 58 40 153 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query3926 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 58 50 40 16 1 1 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 58 1 16 1 33 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2730 ordered_query3887
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1331 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 58 50 1 153 2 23 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2738 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0107_0107 :
    rowColumnCheck integerGrams directData pair0107 107 = true :=
  row_decoded_column integerGrams directData pair0107 pair0107 107 pair_query0107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair0107 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0107 pair0107 1 41 1 41 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0107.permutations
    pair_query0107.permutations (row_hnum_of_cached_queries integerGrams directData pair0107 pair0107 107 107 13 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0107
    pair_query0107 holo_map013 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 41 41 0 0 1 41 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0108 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 41 1 41 13 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0108 ordered_query0108 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 1 41 1 13 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2748 ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    41 1 1 0 0 41 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2788 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2748 (by decide +kernel) )) scalar030_06)

theorem coefficient_0107_0296 :
    rowColumnCheck integerGrams directData pair0107 296 = true :=
  row_decoded_column integerGrams directData pair0107 pair0296 296 pair_query0296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair0296 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0107
    pair0296 1 41 4 38 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0107.permutations pair_query0296.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0107 pair0296 107 296 13 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0107 pair_query0296 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4 38 41 12 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0071 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38 4 41 1 1 1 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0105 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4 38 1 1 1 14 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2751
    ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 4 1 12 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0107_0357 :
    rowColumnCheck integerGrams directData pair0107 357 = true :=
  row_decoded_column integerGrams directData pair0107 pair0357 357 pair_query0357.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair0357 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0107
    pair0357 1 41 5 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0107.permutations pair_query0357.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0107 pair0357 107 357 13 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0107 pair_query0357 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5 37 41 4 1 1 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0072
    ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 37 5 41 9 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0104 ordered_query0376 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 5 37 1 9 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2752 ordered_query2480 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 5 1 4 1 17 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2784 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0691 (by decide +kernel) )) scalar030_03)

theorem coefficient_0107_0421 :
    rowColumnCheck integerGrams directData pair0107 421 = true :=
  row_decoded_column integerGrams directData pair0107 pair0421 421 pair_query0421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair0421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0107 pair0421 1 41 6 40 0 0 0 0 0 pair_query0107.permutations pair_query0421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0107 pair0421 107 421 13 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0107 pair_query0421 holo_map013 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 6 40
    41 132 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 40 6 41 137 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0107 ordered_query0443 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 6 40 1 137 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2753 ordered_query2681 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 6 1 132 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0403 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0107_0480 :
    rowColumnCheck integerGrams directData pair0107 480 = true :=
  row_decoded_column integerGrams directData pair0107 pair0480 480 pair_query0480.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair0480 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0107 pair0480 1 41 7 39 0 0 0 0 0 pair_query0107.permutations pair_query0480.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0107 pair0480 107 480 13 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0107 pair_query0480 holo_map013 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 7 39
    41 140 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 39 7 41 129 2 9 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query0510 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0254
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 7 39 1 129 2 11 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2754 ordered_query2614 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0326 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 7 1 140 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0470 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0107_0601 :
    rowColumnCheck integerGrams directData pair0107 601 = true :=
  row_decoded_column integerGrams directData pair0107 pair0601 601 pair_query0601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair0601 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0107 pair0601 1 41 9 43 0 0 0 0 0 pair_query0107.permutations pair_query0601.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0107 pair0601 107 601 13 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0107 pair_query0601 holo_map013 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 43
    41 68 1 1 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 43 9 41 73 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query0644 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 9 43 1 73 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2756 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 9 1 68 1 27 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1091 (by decide +kernel) )) scalar065_10)

theorem coefficient_0107_0822 :
    rowColumnCheck integerGrams directData pair0107 822 = true :=
  row_decoded_column integerGrams directData pair0107 pair0822 822 pair_query0822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair0822 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0107 pair0822 1 41 13 42 0 0 0 0 0 pair_query0107.permutations pair_query0822.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0107 pair0822 107 822 13 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0107 pair_query0822 holo_map013 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13 42
    41 64 1 1 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 42 13 41 77 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query0912 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 13 42 1 77 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2760 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 13 1 64 1 37 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query0872 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1491 (by decide +kernel) )) scalar065_10)

theorem coefficient_0107_2101 :
    rowColumnCheck integerGrams directData pair0107 2101 = true :=
  row_decoded_column integerGrams directData pair0107 pair2101 2101 pair_query2101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair2101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0107 pair2101 1 41 48 61 0 0 0 0 0 pair_query0107.permutations pair_query2101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0107 pair2101 107 2101 13 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0107 pair_query2101 holo_map013 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 61
    41 17 1 1 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0074 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 61 48 41 28 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query3257 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 48 61 1 28 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2795 ordered_query4088 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61 48 1 17 1 24 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2808 ordered_query3217
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0971 (by decide +kernel) )) scalar065_10)

theorem coefficient_0107_2149 :
    rowColumnCheck integerGrams directData pair0107 2149 = true :=
  row_decoded_column integerGrams directData pair0107 pair2149 2149 pair_query2149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0107 pair2149 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0107 pair2149 1 41 51 58 0 0 0 0 0 pair_query0107.permutations pair_query2149.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0107 pair2149 107 2149 13 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0107 pair_query2149 holo_map013 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 51 58
    41 29 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query3927 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 58 51 41 16 1 1 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3458 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 51 58 1 16 1 34 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query3887 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 58 51 1 29 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query2805 ordered_query3418 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0108_0108 :
    rowColumnCheck integerGrams directData pair0108 108 = true :=
  row_decoded_column integerGrams directData pair0108 pair0108 108 pair_query0108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair0108 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0108 pair0108 1 42 1 42 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0108.permutations
    pair_query0108.permutations (row_hnum_of_cached_queries integerGrams directData pair0108 pair0108 108 108 77 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0108
    pair_query0108 holo_map077 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 42 42 0 0 1 42 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0109 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 42 1 42 77 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0109 ordered_query0109 mixed_map077 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 1 42 1 77 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2815 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    42 1 1 0 0 42 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2856 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2815 (by decide +kernel) )) scalar030_06)

theorem coefficient_0108_0363 :
    rowColumnCheck integerGrams directData pair0108 363 = true :=
  row_decoded_column integerGrams directData pair0108 pair0363 363 pair_query0363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair0363 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0108 pair0363 1 42 5 43 0 0 0 0 0 pair_query0108.permutations pair_query0363.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0108 pair0363 108 363 77 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0108 pair_query0363 holo_map077 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    43 42 4 1 1 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0077 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 43 5 42 73 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query0377 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 5 43 1 73 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2819 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 5 1 4 1 27 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2857 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1091 (by decide +kernel) )) scalar065_10)

theorem coefficient_0108_0538 :
    rowColumnCheck integerGrams directData pair0108 538 = true :=
  row_decoded_column integerGrams directData pair0108 pair0538 538 pair_query0538.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair0538 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0108
    pair0538 1 42 8 38 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0108.permutations pair_query0538.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0108 pair0538 108 538 77 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0108 pair_query0538 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 38 42 76 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0075 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38 8 42 1 1 1 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0105 ordered_query0578 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 8 38 1 1 1 15 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2822
    ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 8 1 76 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0108_0595 :
    rowColumnCheck integerGrams directData pair0108 595 = true :=
  row_decoded_column integerGrams directData pair0108 pair0595 595 pair_query0595.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair0595 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0108
    pair0595 1 42 9 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0108.permutations pair_query0595.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0108 pair0595 108 595 77 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0108 pair_query0595 holo_map077
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 37 42 68 1 1 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0076 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 37 9 42 9 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0104 ordered_query0645 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 9 37 1 9 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2823 ordered_query2480 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 9 1 68 1 17 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2851 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0691 (by decide +kernel) )) scalar030_03)

theorem coefficient_0108_0655 :
    rowColumnCheck integerGrams directData pair0108 655 = true :=
  row_decoded_column integerGrams directData pair0108 pair0655 655 pair_query0655.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair0655 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0108 pair0655 1 42 10 40 0 0 0 0 0 pair_query0108.permutations pair_query0655.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0108 pair0655 108 655 77 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0108 pair_query0655 holo_map077 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 10 40
    42 196 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 40 10 42 137 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0107 ordered_query0712 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 10 40 1 137 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2824 ordered_query2681 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 10 1 196 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0671
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0108_0710 :
    rowColumnCheck integerGrams directData pair0108 710 = true :=
  row_decoded_column integerGrams directData pair0108 pair0710 710 pair_query0710.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair0710 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0108 pair0710 1 42 11 39 0 0 0 0 0 pair_query0108.permutations pair_query0710.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0108 pair0710 108 710 77 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0108 pair_query0710 holo_map077 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 11 39
    42 204 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 39 11 42 129 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query0779 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0255
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 11 39 1 129 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2825 ordered_query2614 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 11 1 204 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0738
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0108_0821 :
    rowColumnCheck integerGrams directData pair0108 821 = true :=
  row_decoded_column integerGrams directData pair0108 pair0821 821 pair_query0821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair0821 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0108 pair0821 1 42 13 41 0 0 0 0 0 pair_query0108.permutations pair_query0821.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0108 pair0821 108 821 77 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0108 pair_query0821 holo_map077 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13
    41 42 64 1 1 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 41 13 42 13 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query0913 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 13 41 1 13 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2827 ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 13 1 64 1 27 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2855 ordered_query0872 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1091 (by decide +kernel) )) scalar065_10)

theorem coefficient_0108_2102 :
    rowColumnCheck integerGrams directData pair0108 2102 = true :=
  row_decoded_column integerGrams directData pair0108 pair2102 2102 pair_query2102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair2102 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0108 pair2102 1 42 48 62 0 0 0 0 0 pair_query0108.permutations pair_query2102.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0108 pair2102 108 2102 77 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0108 pair_query2102 holo_map077 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 62
    42 17 1 1 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query4196 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0075 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 62 48 42 92 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0129 ordered_query3258 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 48 62 1 92 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2862 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 62 48 1 17 1 25 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2876 ordered_query3217
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1011 (by decide +kernel) )) scalar065_10)

theorem coefficient_0108_2164 :
    rowColumnCheck integerGrams directData pair0108 2164 = true :=
  row_decoded_column integerGrams directData pair0108 pair2164 2164 pair_query2164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0108 pair2164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0108 pair2164 1 42 52 58 0 0 0 0 0 pair_query0108.permutations pair_query2164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0108 pair2164 108 2164 77 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0108 pair_query2164 holo_map077 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 52 58
    42 93 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query3928 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 58 52 42 16 1 1 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 52 58 1 16 1 35 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2866 ordered_query3887 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 58 52 1 93 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query2872 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0109_0109 :
    rowColumnCheck integerGrams directData pair0109 109 = true :=
  row_decoded_column integerGrams directData pair0109 pair0109 109 pair_query0109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair0109 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0109 pair0109 1 43 1 43 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0109.permutations
    pair_query0109.permutations (row_hnum_of_cached_queries integerGrams directData pair0109 pair0109 109 109 73 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0109
    pair_query0109 holo_map073 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 43 43 0 0 1 43 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0110 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 43 1 43 73 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0110 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 1 43 1 73 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2882 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    43 1 1 0 0 43 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2924 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2882 (by decide +kernel) )) scalar030_06)

theorem coefficient_0109_0362 :
    rowColumnCheck integerGrams directData pair0109 362 = true :=
  row_decoded_column integerGrams directData pair0109 pair0362 362 pair_query0362.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair0362 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0109 pair0362 1 43 5 42 0 0 0 0 0 pair_query0109.permutations pair_query0362.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0109 pair0362 109 362 73 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0109 pair_query0362 holo_map073 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    42 43 4 1 1 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0067 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 42 5 43 77 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query0378 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 5 42 1 77 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2886 ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 5 1 4 1 37 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2923 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1491 (by decide +kernel) )) scalar065_10)

theorem coefficient_0109_0599 :
    rowColumnCheck integerGrams directData pair0109 599 = true :=
  row_decoded_column integerGrams directData pair0109 pair0599 599 pair_query0599.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair0599 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0109 pair0599 1 43 9 41 0 0 0 0 0 pair_query0109.permutations pair_query0599.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0109 pair0599 109 599 73 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0109 pair_query0599 holo_map073 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9
    41 43 68 1 1 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 41 9 43 13 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query0646 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 9 41 1 13 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2890 ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 9 1 68 1 37 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query0604 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1491 (by decide +kernel) )) scalar065_10)

theorem coefficient_0109_0764 :
    rowColumnCheck integerGrams directData pair0109 764 = true :=
  row_decoded_column integerGrams directData pair0109 pair0764 764 pair_query0764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair0764 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0109
    pair0764 1 43 12 38 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0109.permutations pair_query0764.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0109 pair0764 109 764 73 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0109 pair_query0764 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 12 38 43 72 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0079 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38 12 43 1 1 1 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0105 ordered_query0847 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 12 38 1 1 1 16 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2893
    ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 12 1 72 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2919 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0109_0817 :
    rowColumnCheck integerGrams directData pair0109 817 = true :=
  row_decoded_column integerGrams directData pair0109 pair0817 817 pair_query0817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair0817 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0109
    pair0817 1 43 13 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0109.permutations pair_query0817.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0109 pair0817 109 817 73 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0109 pair_query0817 holo_map073
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13 37 43 64 1 1 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0080 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 37 13 43 9 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0104 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 13 37 1 9 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2894 ordered_query2480 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 13 1 64 1 17 11 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2918 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0691 (by decide +kernel) )) scalar030_03)

theorem coefficient_0109_0873 :
    rowColumnCheck integerGrams directData pair0109 873 = true :=
  row_decoded_column integerGrams directData pair0109 pair0873 873 pair_query0873.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair0873 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0109 pair0873 1 43 14 40 0 0 0 0 0 pair_query0109.permutations pair_query0873.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0109 pair0873 109 873 73 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0109 pair_query0873 holo_map073 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 14 40
    43 192 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 40 14 43 137 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0107 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 40 1 137 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2895 ordered_query2681 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 14 1 192 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2921 ordered_query0939
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) )) scalar065_10)

theorem coefficient_0109_0924 :
    rowColumnCheck integerGrams directData pair0109 924 = true :=
  row_decoded_column integerGrams directData pair0109 pair0924 924 pair_query0924.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair0924 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0109 pair0924 1 43 15 39 0 0 0 0 0 pair_query0109.permutations pair_query0924.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0109 pair0924 109 924 73 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0109 pair_query0924 holo_map073 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 15 39
    43 200 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 39 15 43 129 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0256
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 15 39 1 129 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2896 ordered_query2614 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 15 1 200 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2920 ordered_query1006
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0109_2103 :
    rowColumnCheck integerGrams directData pair0109 2103 = true :=
  row_decoded_column integerGrams directData pair0109 pair2103 2103 pair_query2103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair2103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0109 pair2103 1 43 48 63 0 0 0 0 0 pair_query0109.permutations pair_query2103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0109 pair2103 109 2103 73 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0109 pair_query2103 holo_map073 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 63
    43 17 1 1 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 63 48 43 88 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0130 ordered_query3259 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 48 63 1 88 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2929 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 63 48 1 17 1 26 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2944 ordered_query3217
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1051 (by decide +kernel) )) scalar065_10)

theorem coefficient_0109_2178 :
    rowColumnCheck integerGrams directData pair0109 2178 = true :=
  row_decoded_column integerGrams directData pair0109 pair2178 2178 pair_query2178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0109 pair2178 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0109 pair2178 1 43 53 58 0 0 0 0 0 pair_query0109.permutations pair_query2178.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0109 pair2178 109 2178 73 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0109 pair_query2178 holo_map073 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 53 58
    43 89 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 58 53 43 16 1 1 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0125 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 58 1 16 1 36 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2934 ordered_query3887 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 58 53 1 89 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3
    ordered_query2939 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0110_0110 :
    rowColumnCheck integerGrams directData pair0110 110 = true :=
  row_decoded_column integerGrams directData pair0110 pair0110 110 pair_query0110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0110 pair0110 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0110 pair0110 1 44 1 44 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0110.permutations
    pair_query0110.permutations (row_hnum_of_cached_queries integerGrams directData pair0110 pair0110 110 110 11 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0110
    pair_query0110 holo_map011 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 44 44 0 0 1 44 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0111 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 44 1 44 11 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0111 ordered_query0111 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 1 44 1 11 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2949 ordered_query2949 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    44 1 1 0 0 44 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2992 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2949 (by decide +kernel) )) scalar030_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
