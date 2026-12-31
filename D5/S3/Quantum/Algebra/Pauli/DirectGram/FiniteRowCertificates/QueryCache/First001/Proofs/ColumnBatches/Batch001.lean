/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch001.coefficient_0069_0264
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0069_0264 :
    rowColumnCheck integerGrams directData pair0069 264 = true :=
  row_decoded_column integerGrams directData pair0069 pair0264 264 pair_query0264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair0264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair0264 1 3 4 6 0 0 0 0 0 pair_query0069.permutations pair_query0264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair0264 69 264 136 1 10 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query0264 holo_map136 holo_dim1 holo_nums1 entry_holo1_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4
    6 3 12 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0071 ordered_query0405 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 6 4 3 132 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query0271 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 3 4 6 1 132 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0205 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 6 4 1 12 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0207 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_0327 :
    rowColumnCheck integerGrams directData pair0069 327 = true :=
  row_decoded_column integerGrams directData pair0069 pair0327 327 pair_query0327.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair0327 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair0327 1 3 5 7 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query0327.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair0327 69 327 136 1 10 11 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query0327 holo_map136 holo_dim1 holo_nums1 entry_holo1_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5 7 3 4 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0072 ordered_query0472 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 7 5 3 140 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0074 ordered_query0338 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 5 7 1 140 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0206 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 7 5 1 4 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0208 ordered_query0336 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0069_0510 :
    rowColumnCheck integerGrams directData pair0069 510 = true :=
  row_decoded_column integerGrams directData pair0069 pair0510 510 pair_query0510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair0510 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair0510 1 3 8 10 0 0 0 0 0 pair_query0069.permutations pair_query0510.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair0510 69 510 136 1 10 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query0510 holo_map136 holo_dim1 holo_nums1 entry_holo1_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8
    10 3 76 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0673 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 10 8 3 196 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0539 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 8 10 1 196 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0209 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 10 8 1 76 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0211 ordered_query0537 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_0569 :
    rowColumnCheck integerGrams directData pair0069 569 = true :=
  row_decoded_column integerGrams directData pair0069 pair0569 569 pair_query0569.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair0569 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair0569 1 3 9 11 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query0569.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair0569 69 569 136 1 10 12 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query0569 holo_map136 holo_dim1 holo_nums1 entry_holo1_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 11 3 68 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0076 ordered_query0740 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 11 9 3 204 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0078 ordered_query0606 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 9 11 1 204 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0210 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 11 9 1 68 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0212 ordered_query0604 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0069_0740 :
    rowColumnCheck integerGrams directData pair0069 740 = true :=
  row_decoded_column integerGrams directData pair0069 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair0740 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair0740 1 3 12 14 0 0 0 0 0 pair_query0069.permutations pair_query0740.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair0740 69 740 136 1 10 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query0740 holo_map136 holo_dim1 holo_nums1 entry_holo1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    12 14 3 72 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0941 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 14 12 3 192 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0807 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 12 14 1 192 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0213 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 14 12 1 72 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0215 ordered_query0805 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_0795 :
    rowColumnCheck integerGrams directData pair0069 795 = true :=
  row_decoded_column integerGrams directData pair0069 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair0795 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair0795 1 3 13 15 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair0795 69 795 136 1 10 13 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0213 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13 15 3 64 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0080 ordered_query1008 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 15 13 3 200 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0082 ordered_query0874 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 13 15 1 200 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0214 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 15 13 1 64 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0216 ordered_query0872 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0069_0954 :
    rowColumnCheck integerGrams directData pair0069 954 = true :=
  row_decoded_column integerGrams directData pair0069 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair0954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair0954 1 3 16 18 0 0 0 0 0 pair_query0069.permutations pair_query0954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair0954 69 954 136 1 10 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query0954 holo_map136 holo_dim1 holo_nums1 entry_holo1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    16 18 3 10 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0083 ordered_query1209 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 18 16 3 130 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query1075 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 16 18 1 130 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0217 ordered_query1207 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 18 16 1 10 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0219 ordered_query1073 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_1005 :
    rowColumnCheck integerGrams directData pair0069 1005 = true :=
  row_decoded_column integerGrams directData pair0069 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair1005 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair1005 1 3 17 19 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair1005 69 1005 136 1 10 14 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0214 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17 19 3 2 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0084 ordered_query1276 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 19 17 3 138 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0086 ordered_query1142 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 17 19 1 138 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0218 ordered_query1274 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 19 17 1 2 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0220 ordered_query1140
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0069_1290 :
    rowColumnCheck integerGrams directData pair0069 1290 = true :=
  row_decoded_column integerGrams directData pair0069 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair1290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair1290 1 3 23 25 0 0 0 0 0 pair_query0069.permutations pair_query1290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair1290 69 1290 136 1 10 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query1290 holo_map136 holo_dim1 holo_nums1 entry_holo1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    23 25 3 42 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0090 ordered_query1678 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 25 23 3 162 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0092 ordered_query1544 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 23 25 1 162 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0224 ordered_query1676 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 25 23 1 42 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0226 ordered_query1542 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_1334 :
    rowColumnCheck integerGrams directData pair0069 1334 = true :=
  row_decoded_column integerGrams directData pair0069 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair1334 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair1334 1 3 24 26 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair1334 69 1334 136 1 10 15 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24 26 3 34 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0091 ordered_query1745 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 26 24 3 170 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0093 ordered_query1611 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 24 26 1 170 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0225 ordered_query1743 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 26 24 1 34 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0227 ordered_query1609
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0069_1577 :
    rowColumnCheck integerGrams directData pair0069 1577 = true :=
  row_decoded_column integerGrams directData pair0069 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair1577 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair1577 1 3 30 32 0 0 0 0 0 pair_query0069.permutations pair_query1577.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair1577 69 1577 136 1 10 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query1577 holo_map136 holo_dim1 holo_nums1 entry_holo1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    30 32 3 40 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0097 ordered_query2147 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 32 30 3 160 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0099 ordered_query2013 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 30 32 1 160 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0231 ordered_query2145
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 32 30 1 40 2 9 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query0233 ordered_query2011 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_1614 :
    rowColumnCheck integerGrams directData pair0069 1614 = true :=
  row_decoded_column integerGrams directData pair0069 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair1614 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair1614 1 3 31 33 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair1614 69 1614 136 1 10 16 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31 33 3 32 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0098 ordered_query2214 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 33 31 3 168 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0100 ordered_query2080
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 31 33 1 168 2 9 19 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0232 ordered_query2212 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 33 31 1 32 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0234
    ordered_query2078 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0069_1815 :
    rowColumnCheck integerGrams directData pair0069 1815 = true :=
  row_decoded_column integerGrams directData pair0069 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair1815 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair1815 1 3 37 39 0 0 0 0 0 pair_query0069.permutations pair_query1815.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair1815 69 1815 136 1 10 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query1815 holo_map136 holo_dim1 holo_nums1 entry_holo1_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    37 39 3 9 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0104 ordered_query2616 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 39 37 3 129 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0106 ordered_query2482 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 37 39 1 129 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0238 ordered_query2614 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 39 37 1 9 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0240 ordered_query2480 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_1845 :
    rowColumnCheck integerGrams directData pair0069 1845 = true :=
  row_decoded_column integerGrams directData pair0069 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair1845 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair1845 1 3 38 40 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair1845 69 1845 136 1 10 17 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38 40 3 1 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0105 ordered_query2683 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 40 38 3 137 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0107 ordered_query2549 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 38 40 1 137 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0239 ordered_query2681 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 40 38 1 1 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0241 ordered_query2547
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0069_2070 :
    rowColumnCheck integerGrams directData pair0069 2070 = true :=
  row_decoded_column integerGrams directData pair0069 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair2070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair2070 1 3 47 49 0 0 0 0 0 pair_query0069.permutations pair_query2070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair2070 69 2070 136 1 10 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query2070 holo_map136 holo_dim1 holo_nums1 entry_holo1_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    47 49 3 25 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0114 ordered_query3286 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 49 47 3 145 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0116 ordered_query3152 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 47 49 1 145 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0248 ordered_query3284 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 49 47 1 25 2 9 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0250 ordered_query3150 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_2090 :
    rowColumnCheck integerGrams directData pair0069 2090 = true :=
  row_decoded_column integerGrams directData pair0069 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair2090 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair2090 1 3 48 50 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair2090 69 2090 136 1 10 18 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 50 3 17 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0115 ordered_query3353 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 50 48 3 153 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0117 ordered_query3219 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 48 50 1 153 2 9 19 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0249 ordered_query3351 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0271 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 3 50 48 1 17 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0251 ordered_query3217
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0069_2225 :
    rowColumnCheck integerGrams directData pair0069 2225 = true :=
  row_decoded_column integerGrams directData pair0069 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair2225 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0069 pair2225 1 3 57 59 0 0 0 0 0 pair_query0069.permutations pair_query2225.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0069 pair2225 69 2225 136 1 10 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0069 pair_query2225 holo_map136 holo_dim1 holo_nums1 entry_holo1_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    57 59 3 24 2 1 18 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0124 ordered_query3956 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 59 57 3 144 2 9 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query3822 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 57 59 1 144 2 1 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0258 ordered_query3954
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 59 57 1 24 2 9 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query0260 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0069_2235 :
    rowColumnCheck integerGrams directData pair0069 2235 = true :=
  row_decoded_column integerGrams directData pair0069 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0069 pair2235 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0069 pair2235 1 3 58 60 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0069.permutations
    pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData pair0069 pair2235 69 2235 136 1 10 19 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query0069 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58 60 3 16 1 1 13 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0125 ordered_query4023 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 60 58 3 152 2 8 18 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0127 ordered_query3889
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 58 60 1 152 2 9 19 28 (-1) (-1)
    (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0259 ordered_query4021 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 3 60 58 1 16 1 3 11 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query0261
    ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0131 (by decide +kernel) )) scalar065_11)

theorem coefficient_0070_0005 :
    rowColumnCheck integerGrams directData pair0070 5 = true :=
  row_decoded_column integerGrams directData pair0070 pair0005 5 pair_query0005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair0005 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0070 pair0005 1 4 0 5 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0070.permutations
    pair_query0005.permutations (row_hnum_of_cached_queries integerGrams directData pair0070 pair0005 70 5 12 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0070
    pair_query0005 holo_map012 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 5 4 8 1 10 11 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0067 ordered_query0339 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    5 0 4 4 1 1 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0072 ordered_query0004 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 0 5 1 4 1 10 11 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1 ordered_query0268
    ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 5 0 1 8 1 1 0 40 1 1
    (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0273 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0040
    (by decide +kernel) )) scalar030_05)

theorem coefficient_0070_0070 :
    rowColumnCheck integerGrams directData pair0070 70 = true :=
  row_decoded_column integerGrams directData pair0070 pair0070 70 pair_query0070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair0070 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0070
    pair0070 1 4 1 4 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0070.permutations pair_query0070.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0070 pair0070 70 70 12 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0070 pair_query0070 holo_map012 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 4 4 0 0 1 4 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0068
    ordered_query0272 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 4 1 4 12 2 1 1 28 1 1
    66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0071 ordered_query0071 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 1 4 1 12 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0269 ordered_query0269 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 4 1 1 0 0 4 1 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0272 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0269 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0070_0138 :
    rowColumnCheck integerGrams directData pair0070 138 = true :=
  row_decoded_column integerGrams directData pair0070 pair0138 138 pair_query0138.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair0138 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0070 pair0138 1 4 2 7 0 0 0 0 0 pair_query0070.permutations pair_query0138.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0070 pair0138 70 138 12 2 1 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0070 pair_query0138 holo_map012 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 7 4
    128 1 30 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query0473 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1211 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 7 2 4 140 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query0138 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 2 7 1 140 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0270 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 7 2 1 128 1 1 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0275 ordered_query0135 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0060 (by decide +kernel) )) scalar065_10)

theorem coefficient_0070_0201 :
    rowColumnCheck integerGrams directData pair0070 201 = true :=
  row_decoded_column integerGrams directData pair0070 pair0201 201 pair_query0201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair0201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0070 pair0201 1 4 3 6 0 0 0 0 0 pair_query0070.permutations pair_query0201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0070 pair0201 70 201 12 2 1 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0070 pair_query0201 holo_map012 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 6 4
    136 1 20 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0070 ordered_query0406 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0811 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 6 3 4 132 2 9 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query0205 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0253 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 3 6 1 132 2 10 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0271 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 6 3 1 136 1 1 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0274 ordered_query0202 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0070 (by decide +kernel) )) scalar065_10)

theorem coefficient_0070_0513 :
    rowColumnCheck integerGrams directData pair0070 513 = true :=
  row_decoded_column integerGrams directData pair0070 pair0513 513 pair_query0513.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair0513 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0070 pair0513 1 4 8 13 0 0 0 0 0 pair_query0070.permutations pair_query0513.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0070 pair0513 70 513 12 2 1 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0070 pair_query0513 holo_map012 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 13
    4 76 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0875 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 13 8 4 64 1 1 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0540 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0060 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 8 13 1 64 1 30 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0276 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 13 8 1 76 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0281 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0070_0570 :
    rowColumnCheck integerGrams directData pair0070 570 = true :=
  row_decoded_column integerGrams directData pair0070 pair0570 570 pair_query0570.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair0570 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0070 pair0570 1 4 9 12 0 0 0 0 0 pair_query0070.permutations pair_query0570.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0070 pair0570 70 570 12 2 1 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0070 pair_query0570 holo_map012 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 12
    4 68 1 1 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0808 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 12 9 4 72 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0607 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 4 9 12 1 72 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0277 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 12 9 1 68 1 20 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0280 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0811 (by decide +kernel) )) scalar065_10)

theorem coefficient_0070_0630 :
    rowColumnCheck integerGrams directData pair0070 630 = true :=
  row_decoded_column integerGrams directData pair0070 pair0630 630 pair_query0630.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair0630 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0070 pair0630 1 4 10 15 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0070.permutations
    pair_query0630.permutations (row_hnum_of_cached_queries integerGrams directData pair0070 pair0630 70 630 12 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0070
    pair_query0630 holo_map012 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 10 15 4 196 2 9 25 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0077 ordered_query1009 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0277 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 15 10 4 200 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0082 ordered_query0674 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 10 15 1 200 2 24 19 28 (-1) (-1) (-36054716399599463140659507423)
    (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0278 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 4 15 10 1 196 2 20 18 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0283 ordered_query0671 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0578 (by decide +kernel) )) scalar056_12)

theorem coefficient_0070_0685 :
    rowColumnCheck integerGrams directData pair0070 685 = true :=
  row_decoded_column integerGrams directData pair0070 pair0685 685 pair_query0685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair0685 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0070
    pair0685 1 4 11 14 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0070.permutations pair_query0685.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0070 pair0685 70 685 12 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0070 pair_query0685 holo_map012
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 11 14 4 204 2 8 25 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0078 ordered_query0942 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 14 11 4 192 2 9 21 28 (-1)
    (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0741 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 11 14 1 192 2 24 18 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0279 ordered_query0939
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0690 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 14 11 1 204 2 20 19 28 (-1) (-1) 36054716399599463140659507423
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0282 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_00)

theorem coefficient_0070_1006 :
    rowColumnCheck integerGrams directData pair0070 1006 = true :=
  row_decoded_column integerGrams directData pair0070 pair1006 1006 pair_query1006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair1006 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0070 pair1006 1 4 17 20 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0070.permutations
    pair_query1006.permutations (row_hnum_of_cached_queries integerGrams directData pair0070 pair1006 70 1006 12 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0070
    pair_query1006 holo_map012 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17 20 4 2 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0084 ordered_query1344 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 20 17 4 14 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0087 ordered_query1143 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 17 20 1 14 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0285 ordered_query1341 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    20 17 1 2 1 4 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0288 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0171 (by decide +kernel) )) scalar063_03)

theorem coefficient_0070_1335 :
    rowColumnCheck integerGrams directData pair0070 1335 = true :=
  row_decoded_column integerGrams directData pair0070 pair1335 1335 pair_query1335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair1335 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0070 pair1335 1 4 24 27 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0070.permutations
    pair_query1335.permutations (row_hnum_of_cached_queries integerGrams directData pair0070 pair1335 70 1335 12 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0070
    pair_query1335 holo_map012 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24 27 4 34 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0091 ordered_query1813 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 27 24 4 46 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0094 ordered_query1612 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 24 27 1 46 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0292 ordered_query1810 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    27 24 1 34 1 4 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0295 ordered_query1609 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0171 (by decide +kernel) )) scalar063_03)

theorem coefficient_0070_1615 :
    rowColumnCheck integerGrams directData pair0070 1615 = true :=
  row_decoded_column integerGrams directData pair0070 pair1615 1615 pair_query1615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair1615 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0070 pair1615 1 4 31 34 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0070.permutations
    pair_query1615.permutations (row_hnum_of_cached_queries integerGrams directData pair0070 pair1615 70 1615 12 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0070
    pair_query1615 holo_map012 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31 34 4 32 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0098 ordered_query2282 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 34 31 4 44 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0101 ordered_query2081 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 31 34 1 44 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0299 ordered_query2279 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    34 31 1 32 1 4 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0302 ordered_query2078 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0171 (by decide +kernel) )) scalar063_03)

theorem coefficient_0070_1846 :
    rowColumnCheck integerGrams directData pair0070 1846 = true :=
  row_decoded_column integerGrams directData pair0070 pair1846 1846 pair_query1846.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair1846 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0070 pair1846 1 4 38 41 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0070.permutations
    pair_query1846.permutations (row_hnum_of_cached_queries integerGrams directData pair0070 pair1846 70 1846 12 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0070
    pair_query1846 holo_map012 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38 41 4 1 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0105 ordered_query2751 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 41 38 4 13 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0108 ordered_query2550 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 38 41 1 13 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0306 ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    41 38 1 1 1 4 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0309 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0171 (by decide +kernel) )) scalar063_03)

theorem coefficient_0070_2091 :
    rowColumnCheck integerGrams directData pair0070 2091 = true :=
  row_decoded_column integerGrams directData pair0070 pair2091 2091 pair_query2091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair2091 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0070 pair2091 1 4 48 51 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0070.permutations
    pair_query2091.permutations (row_hnum_of_cached_queries integerGrams directData pair0070 pair2091 70 2091 12 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0070
    pair_query2091 holo_map012 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 48 51 4 17 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0115 ordered_query3421 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 51 48 4 29 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0118 ordered_query3220 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 48 51 1 29 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0316 ordered_query3418 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    51 48 1 17 1 4 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0319 ordered_query3217 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0171 (by decide +kernel) )) scalar063_03)

theorem coefficient_0070_2236 :
    rowColumnCheck integerGrams directData pair0070 2236 = true :=
  row_decoded_column integerGrams directData pair0070 pair2236 2236 pair_query2236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0070 pair2236 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0070 pair2236 1 4 58 61 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0070.permutations
    pair_query2236.permutations (row_hnum_of_cached_queries integerGrams directData pair0070 pair2236 70 2236 12 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0070
    pair_query2236 holo_map012 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58 61 4 16 1 1 14 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0125 ordered_query4091 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0054 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 61 58 4 28 3 0 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0128 ordered_query3890 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4 58 61 1 28 3 1 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query0326 ordered_query4088 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 4
    61 58 1 16 1 4 11 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query0329 ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0171 (by decide +kernel) )) scalar063_03)

theorem coefficient_0071_0004 :
    rowColumnCheck integerGrams directData pair0071 4 = true :=
  row_decoded_column integerGrams directData pair0071 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0004 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0071 pair0004 1 5 0 4 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0071.permutations
    pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData pair0071 pair0004 71 4 4 1 1 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0071
    pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 4 5 8 1 10 1 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0067 ordered_query0273 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0401 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    4 0 5 12 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0071 ordered_query0005 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 0 4 1 12 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0335
    ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 4 0 1 8 1 11 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query0339 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0440
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0071_0071 :
    rowColumnCheck integerGrams directData pair0071 71 = true :=
  row_decoded_column integerGrams directData pair0071 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0071 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0071 pair0071 1 5 1 5 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0071.permutations
    pair_query0071.permutations (row_hnum_of_cached_queries integerGrams directData pair0071 pair0071 71 71 4 1 1 1 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0071
    pair_query0071 holo_map004 holo_dim1 holo_nums1 entry_holo1_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 5 5 0 0 1 5 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query0340 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 5 1 5 4 1 1 1 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0072 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 1 5 1 4 1 11 11 40 1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
    ordered_query0336 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 5 1 1 0 0 5 1 67 1 1
    (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query0340 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0336 (by decide +kernel) )) scalar057_06)

theorem coefficient_0071_0137 :
    rowColumnCheck integerGrams directData pair0071 137 = true :=
  row_decoded_column integerGrams directData pair0071 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0137 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0071 pair0137 1 5 2 6 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0071.permutations
    pair_query0137.permutations (row_hnum_of_cached_queries integerGrams directData pair0071 pair0137 71 137 4 1 1 2 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0071
    pair_query0137 holo_map004 holo_dim1 holo_nums1 entry_holo1_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 6 5 128 1 30 21 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0069 ordered_query0407 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 6 2 5 132 2 9 8 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0073 ordered_query0139 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 2 6 1 132 2 19 18 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0337 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 6 2 1 128 1 31 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0341 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1260 (by decide +kernel) )) scalar057_01)

theorem coefficient_0071_0202 :
    rowColumnCheck integerGrams directData pair0071 202 = true :=
  row_decoded_column integerGrams directData pair0071 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0202 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0071 pair0202 1 5 3 7 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0071.permutations
    pair_query0202.permutations (row_hnum_of_cached_queries integerGrams directData pair0071 pair0202 71 202 4 1 1 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0071
    pair_query0202 holo_map004 holo_dim1 holo_nums1 entry_holo1_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 7 5 136 1 20 31 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0070 ordered_query0474 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0831 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 7 3 5 140 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0074 ordered_query0206 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 3 7 1 140 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query0338 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 5 7 3 1 136 1 21 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0342 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0870 (by decide +kernel) )) scalar057_01)

theorem coefficient_0071_0512 :
    rowColumnCheck integerGrams directData pair0071 512 = true :=
  row_decoded_column integerGrams directData pair0071 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0512 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair0512 1 5 8 12 0 0 0 0 0 pair_query0071.permutations pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair0512 71 512 4 1 1 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 12 5
    76 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0075 ordered_query0809 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 12 8 5 72 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0079 ordered_query0541 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 5 8 12 1 72 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0343 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 12 8 1 76 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0347 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_0571 :
    rowColumnCheck integerGrams directData pair0071 571 = true :=
  row_decoded_column integerGrams directData pair0071 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0571 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair0571 1 5 9 13 0 0 0 0 0 pair_query0071.permutations pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair0571 71 571 4 1 1 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 13 5
    68 1 1 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0876 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 13 9 5 64 1 1 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0608 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0061 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 5 9 13 1 64 1 31 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0344 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 13 9 1 68 1 21 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0348 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0851 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_0629 :
    rowColumnCheck integerGrams directData pair0071 629 = true :=
  row_decoded_column integerGrams directData pair0071 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0629 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair0629 1 5 10 14 0 0 0 0 0 pair_query0071.permutations pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair0629 71 629 4 1 1 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 10 14
    5 196 2 9 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0943 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0278 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 14 10 5 192 2 9 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0675 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0274
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 10 14 1 192 2 27 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0345 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0774 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 14 10 1 196 2 23 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0349 ordered_query0671 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_0686 :
    rowColumnCheck integerGrams directData pair0071 686 = true :=
  row_decoded_column integerGrams directData pair0071 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0686 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair0686 1 5 11 15 0 0 0 0 0 pair_query0071.permutations pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair0686 71 686 4 1 1 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 11 15
    5 204 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query1010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 15 11 5 200 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0742 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0247
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 11 15 1 200 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0346 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 15 11 1 204 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0350 ordered_query0738 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_0956 :
    rowColumnCheck integerGrams directData pair0071 956 = true :=
  row_decoded_column integerGrams directData pair0071 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair0956 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071
    pair0956 1 5 16 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0071.permutations pair_query0956.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0071 pair0956 71 956 4 1 1 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0071 pair_query0956 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 16 20 5 10 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0083 ordered_query1345 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 20 16 5 14 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0087 ordered_query1077 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 5 16 20 1 14 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0351 ordered_query1341 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 20 16 1 10 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0355 ordered_query1073 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0071_1198 :
    rowColumnCheck integerGrams directData pair0071 1198 = true :=
  row_decoded_column integerGrams directData pair0071 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair1198 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair1198 1 5 21 22 0 0 0 0 0 pair_query0071.permutations pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair1198 71 1198 4 1 1 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 21 22
    5 78 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0088 ordered_query1479 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 22 21 5 74 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0089 ordered_query1412 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 21 22 1 74 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0356 ordered_query1475 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 22 21 1 78 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0357 ordered_query1408 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_1292 :
    rowColumnCheck integerGrams directData pair0071 1292 = true :=
  row_decoded_column integerGrams directData pair0071 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair1292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071
    pair1292 1 5 23 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0071.permutations pair_query1292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0071 pair1292 71 1292 4 1 1 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0071 pair_query1292 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 23 27 5 42 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0090 ordered_query1814 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 27 23 5 46 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0094 ordered_query1546 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 5 23 27 1 46 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0358 ordered_query1810 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 27 23 1 42 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0362 ordered_query1542 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0071_1499 :
    rowColumnCheck integerGrams directData pair0071 1499 = true :=
  row_decoded_column integerGrams directData pair0071 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair1499 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair1499 1 5 28 29 0 0 0 0 0 pair_query0071.permutations pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair1499 71 1499 4 1 1 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 28 29
    5 110 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0095 ordered_query1948 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 29 28 5 106 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0096 ordered_query1881 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 28 29 1 106 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0363 ordered_query1944 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 29 28 1 110 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0364 ordered_query1877 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_1579 :
    rowColumnCheck integerGrams directData pair0071 1579 = true :=
  row_decoded_column integerGrams directData pair0071 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair1579 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071
    pair1579 1 5 30 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0071.permutations pair_query1579.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0071 pair1579 71 1579 4 1 1 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0071 pair_query1579 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 30 34 5 40 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0097 ordered_query2283 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 34
    30 5 44 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0101 ordered_query2015 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 30 34 1 44 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0365 ordered_query2279 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 34 30 1 40 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0369 ordered_query2011 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_0071_1751 :
    rowColumnCheck integerGrams directData pair0071 1751 = true :=
  row_decoded_column integerGrams directData pair0071 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair1751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair1751 1 5 35 36 0 0 0 0 0 pair_query0071.permutations pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair1751 71 1751 4 1 1 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 35 36
    5 108 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0102 ordered_query2417 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 36 35 5 104 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0103 ordered_query2350 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 35 36 1 104 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0370 ordered_query2413 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 36 35 1 108 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0371 ordered_query2346 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_1817 :
    rowColumnCheck integerGrams directData pair0071 1817 = true :=
  row_decoded_column integerGrams directData pair0071 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair1817 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071
    pair1817 1 5 37 41 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0071.permutations pair_query1817.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0071 pair1817 71 1817 4 1 1 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0071 pair_query1817 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 37 41 5 9 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0104 ordered_query2752 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 41 37 5 13 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0108 ordered_query2484 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 5 37 41 1 13 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0372 ordered_query2748 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 41 37 1 9 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0376 ordered_query2480 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0071_1954 :
    rowColumnCheck integerGrams directData pair0071 1954 = true :=
  row_decoded_column integerGrams directData pair0071 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair1954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair1954 1 5 42 43 0 0 0 0 0 pair_query0071.permutations pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair1954 71 1954 4 1 1 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 42 43
    5 77 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query2886 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 43 42 5 73 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query2819 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 42 43 1 73 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0377 ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 43 42 1 77 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0378 ordered_query2815 mixed_map077
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_2072 :
    rowColumnCheck integerGrams directData pair0071 2072 = true :=
  row_decoded_column integerGrams directData pair0071 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair2072 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071
    pair2072 1 5 47 51 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0071.permutations pair_query2072.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0071 pair2072 71 2072 4 1 1 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0071 pair_query2072 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 47 51 5 25 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0114 ordered_query3422 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 51 47 5 29 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0118 ordered_query3154 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 5 47 51 1 29 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0382 ordered_query3418 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 51 47 1 25 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0386 ordered_query3150 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) )) scalar057_04)

theorem coefficient_0071_2159 :
    rowColumnCheck integerGrams directData pair0071 2159 = true :=
  row_decoded_column integerGrams directData pair0071 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair2159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair2159 1 5 52 53 0 0 0 0 0 pair_query0071.permutations pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair2159 71 2159 4 1 1 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 52 53
    5 93 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query3556 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 53 52 5 89 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query3489 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 52 53 1 89 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0387 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 53 52 1 93 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0388 ordered_query3485 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0071_2227 :
    rowColumnCheck integerGrams directData pair0071 2227 = true :=
  row_decoded_column integerGrams directData pair0071 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair2227 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071
    pair2227 1 5 57 61 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0071.permutations pair_query2227.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0071 pair2227 71 2227 4 1 1 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0071 pair_query2227 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57 61 5 24 2 1 11 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0124 ordered_query4092 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 61
    57 5 28 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0128 ordered_query3824 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 57 61 1 28 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query0392 ordered_query4088 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 61 57 1 24 2 2 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query0396 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0066 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_0071_2264 :
    rowColumnCheck integerGrams directData pair0071 2264 = true :=
  row_decoded_column integerGrams directData pair0071 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0071 pair2264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0071 pair2264 1 5 62 63 0 0 0 0 0 pair_query0071.permutations pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0071 pair2264 71 2264 4 1 1 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0071 pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 62 63
    5 92 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0129 ordered_query4226 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 63 62 5 88 3 0 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0130 ordered_query4159 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0012
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 62 63 1 88 3 6 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0397 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 5 63 62 1 92 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0398 ordered_query4155 mixed_map092
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_0007 :
    rowColumnCheck integerGrams directData pair0072 7 = true :=
  row_decoded_column integerGrams directData pair0072 pair0007 7 pair_query0007.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair0007 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair0007 1 6 0 7 0 0 0 0 0 pair_query0072.permutations pair_query0007.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair0007 72 7 132 2 9 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query0007 holo_map132 holo_dim2 holo_nums2 entry_holo2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 7
    6 8 1 10 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0431 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 7 0 6 140 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0074 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 6 0 7 1 140 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0402 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 0 1 8 1 21 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0840 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_0072 :
    rowColumnCheck integerGrams directData pair0072 72 = true :=
  row_decoded_column integerGrams directData pair0072 pair0072 72 pair_query0072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair0072 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0072 pair0072 1 6 1 6 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0072.permutations
    pair_query0072.permutations (row_hnum_of_cached_queries integerGrams directData pair0072 pair0072 72 72 132 2 9 9 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0072
    pair_query0072 holo_map132 holo_dim2 holo_nums2 entry_holo2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 6 6 0 0 1 6 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0073 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 6 1 6 132 2 9 9 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0073 ordered_query0073 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 6 1 132 2 18 18 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0403 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    6 1 1 0 0 6 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0408 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0403 (by decide +kernel) )) scalar047_03)

theorem coefficient_0072_0136 :
    rowColumnCheck integerGrams directData pair0072 136 = true :=
  row_decoded_column integerGrams directData pair0072 pair0136 136 pair_query0136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair0136 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0072 pair0136 1 6 2 5 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0072.permutations
    pair_query0136.permutations (row_hnum_of_cached_queries integerGrams directData pair0072 pair0136 72 136 132 2 9 8 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0072 pair_query0136 holo_map132 holo_dim2 holo_nums2 entry_holo2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2 5 6 128 1 30 31 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0069 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 5 2 6 4 1 1 2 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 5 1 4 1 12 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0404 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0491 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 5 2 1 128 1 21 20 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0407 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0860 (by decide +kernel) )) scalar030_02)

theorem coefficient_0072_0199 :
    rowColumnCheck integerGrams directData pair0072 199 = true :=
  row_decoded_column integerGrams directData pair0072 pair0199 199 pair_query0199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair0199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair0199 1 6 3 4 0 0 0 0 0 pair_query0072.permutations pair_query0199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair0199 72 199 132 2 9 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query0199 holo_map132 holo_dim2 holo_nums2 entry_holo2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3
    4 6 136 1 20 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0070 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0801 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 4 3 6 12 2 1 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0071 ordered_query0207 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3 4 1 12 2 18 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 3 1 136 1 11 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0470 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_0515 :
    rowColumnCheck integerGrams directData pair0072 515 = true :=
  row_decoded_column integerGrams directData pair0072 pair0515 515 pair_query0515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair0515 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072
    pair0515 1 6 8 15 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0072.permutations pair_query0515.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0072 pair0515 72 515 132 2 9 10 14 (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0072 pair_query0515 holo_map132
    holo_dim2 holo_nums2 entry_holo2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 15 6 76 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0075 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 15 8 6 200 2 8 20 28 (-1)
    (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0082 ordered_query0542 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0244
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 15 1 200 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query0410 ordered_query1006
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 8 1 76 2 22 10 28 (-1) 1 (-8754044484232528676503037730)
    8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0417 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_01)

theorem coefficient_0072_0572 :
    rowColumnCheck integerGrams directData pair0072 572 = true :=
  row_decoded_column integerGrams directData pair0072 pair0572 572 pair_query0572.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair0572 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair0572 1 6 9 14 0 0 0 0 0 pair_query0072.permutations pair_query0572.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair0572 72 572 132 2 9 13 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query0572 holo_map132 holo_dim2 holo_nums2 entry_holo2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    1 9 14 6 68 1 1 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query0944 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0072 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 14 9 6 192 2 9 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 14 1 192 2 26 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0411 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0746 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 9 1 68 1 22 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query0604 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0891 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_0628 :
    rowColumnCheck integerGrams directData pair0072 628 = true :=
  row_decoded_column integerGrams directData pair0072 pair0628 628 pair_query0628.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair0628 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair0628 1 6 10 13 0 0 0 0 0 pair_query0072.permutations pair_query0628.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair0628 72 628 132 2 9 12 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query0628 holo_map132 holo_dim2 holo_nums2 entry_holo2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    1 10 13 6 196 2 9 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0279 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 13 10 6 64 1 1 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 13 1 64 1 32 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 10 1 196 2 22 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0415 ordered_query0671 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0634 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_0683 :
    rowColumnCheck integerGrams directData pair0072 683 = true :=
  row_decoded_column integerGrams directData pair0072 pair0683 683 pair_query0683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair0683 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0072 pair0683 1 6 11 12 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0072.permutations
    pair_query0683.permutations (row_hnum_of_cached_queries integerGrams directData pair0072 pair0683 72 683 132 2 9 11 14 (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0072
    pair_query0683 holo_map132 holo_dim2 holo_nums2 entry_holo2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 11 12 6 204 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0078 ordered_query0810 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 12 11 6 72 2 1 23 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0079 ordered_query0743 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 12 1 72 2 26 10 28 (-1) 1 8754044484232528676503037730
    (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0413 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0738 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 12 11 1 204 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query0414 ordered_query0738 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0072_1103 :
    rowColumnCheck integerGrams directData pair0072 1103 = true :=
  row_decoded_column integerGrams directData pair0072 pair1103 1103 pair_query1103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair1103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair1103 1 6 19 20 0 0 0 0 0 pair_query0072.permutations pair_query1103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair1103 72 1103 132 2 9 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query1103 holo_map132 holo_dim2 holo_nums2 entry_holo2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    19 20 6 138 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0086 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 20 19 6 14 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0087 ordered_query1279 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 19 20 1 14 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0421 ordered_query1341 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 19 1 138 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0422 ordered_query1274 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_1418 :
    rowColumnCheck integerGrams directData pair0072 1418 = true :=
  row_decoded_column integerGrams directData pair0072 pair1418 1418 pair_query1418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair1418 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair1418 1 6 26 27 0 0 0 0 0 pair_query0072.permutations pair_query1418.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair1418 72 1418 132 2 9 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query1418 holo_map132 holo_dim2 holo_nums2 entry_holo2_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    26 27 6 170 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0093 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 27 26 6 46 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0094 ordered_query1748 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 26 27 1 46 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0428 ordered_query1810 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 26 1 170 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0429 ordered_query1743 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_1684 :
    rowColumnCheck integerGrams directData pair0072 1684 = true :=
  row_decoded_column integerGrams directData pair0072 pair1684 1684 pair_query1684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair1684 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair1684 1 6 33 34 0 0 0 0 0 pair_query0072.permutations pair_query1684.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair1684 72 1684 132 2 9 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query1684 holo_map132 holo_dim2 holo_nums2 entry_holo2_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    33 34 6 168 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0100 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 34 33 6 44 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0101 ordered_query2217 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 33 34 1 44 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0435 ordered_query2279 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 33 1 168 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0436 ordered_query2212
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_1901 :
    rowColumnCheck integerGrams directData pair0072 1901 = true :=
  row_decoded_column integerGrams directData pair0072 pair1901 1901 pair_query1901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair1901 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair1901 1 6 40 41 0 0 0 0 0 pair_query0072.permutations pair_query1901.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair1901 72 1901 132 2 9 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query1901 holo_map132 holo_dim2 holo_nums2 entry_holo2_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    40 41 6 137 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0107 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 41 40 6 13 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0108 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 40 41 1 13 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0442 ordered_query2748 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 40 1 137 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0443 ordered_query2681 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_2126 :
    rowColumnCheck integerGrams directData pair0072 2126 = true :=
  row_decoded_column integerGrams directData pair0072 pair2126 2126 pair_query2126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair2126 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair2126 1 6 50 51 0 0 0 0 0 pair_query0072.permutations pair_query2126.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair2126 72 2126 132 2 9 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query2126 holo_map132 holo_dim2 holo_nums2 entry_holo2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    50 51 6 153 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0117 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 51 50 6 29 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0118 ordered_query3356 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 50 51 1 29 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0452 ordered_query3418 mixed_map029 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 50 1 153 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0453 ordered_query3351 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0072_2251 :
    rowColumnCheck integerGrams directData pair0072 2251 = true :=
  row_decoded_column integerGrams directData pair0072 pair2251 2251 pair_query2251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0072 pair2251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0072 pair2251 1 6 60 61 0 0 0 0 0 pair_query0072.permutations pair_query2251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0072 pair2251 72 2251 132 2 9 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0072 pair_query2251 holo_map132 holo_dim2 holo_nums2 entry_holo2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1
    60 61 6 152 2 8 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 61 60 6 28 3 0 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 60 61 1 28 3 3 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0462 ordered_query4088 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 60 1 152 2 2 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0463 ordered_query4021
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0075 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_0006 :
    rowColumnCheck integerGrams directData pair0073 6 = true :=
  row_decoded_column integerGrams directData pair0073 pair0006 6 pair_query0006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair0006 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair0006 1 7 0 6 0 0 0 0 0 pair_query0073.permutations pair_query0006.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair0006 73 6 140 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query0006 holo_map140 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 0 6
    7 8 1 10 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0067 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0421 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 6 0 7 132 2 9 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0073 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0252 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 7 0 6 1 132 2 17 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0469 ordered_query0403 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 0 1 8 1 31 0 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query0001 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1240 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_0073 :
    rowColumnCheck integerGrams directData pair0073 73 = true :=
  row_decoded_column integerGrams directData pair0073 pair0073 73 pair_query0073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair0073 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0073 pair0073 1 7 1 7 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0073.permutations
    pair_query0073.permutations (row_hnum_of_cached_queries integerGrams directData pair0073 pair0073 73 73 140 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0073
    pair_query0073 holo_map140 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 7 7 0 0 1 7 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0074 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 7 1 7 140 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0074 ordered_query0074 mixed_map140 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 7 1 140 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query0470 ordered_query0470 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    7 1 1 0 0 7 1 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query0476 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_0470 (by decide +kernel) )) scalar047_03)

theorem coefficient_0073_0135 :
    rowColumnCheck integerGrams directData pair0073 135 = true :=
  row_decoded_column integerGrams directData pair0073 pair0135 135 pair_query0135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair0135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0073 pair0135 1 7 2 4 0 0 0 0 0 pair_query0073.permutations pair_query0135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0073 pair0135 73 135 140 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0073 pair_query0135 holo_map140 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 2
    4 7 128 1 30 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0069 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1201 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 4 2 7 12 2 1 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0071 ordered_query0141 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2 4 1 12 2 19 10 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query0269 mixed_map012 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 2 1 128 1 11 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query0135 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0460 (by decide +kernel) )) scalar065_10)

theorem coefficient_0073_0200 :
    rowColumnCheck integerGrams directData pair0073 200 = true :=
  row_decoded_column integerGrams directData pair0073 pair0200 200 pair_query0200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0073 pair0200 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0073 pair0200 1 7 3 5 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0073.permutations
    pair_query0200.permutations (row_hnum_of_cached_queries integerGrams directData pair0073 pair0200 73 200 140 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0073 pair_query0200 holo_map140 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 3 5 7 136 1 20 21 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0070 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0821 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 5 3 7 4 1 1 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0072 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 5 1 4 1 13 11 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query0472 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0531 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 5 3 1 136 1 31 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0474 ordered_query0202 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1270 (by decide +kernel) )) scalar030_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
