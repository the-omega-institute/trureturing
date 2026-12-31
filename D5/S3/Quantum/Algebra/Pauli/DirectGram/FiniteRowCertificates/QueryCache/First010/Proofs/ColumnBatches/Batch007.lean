/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch007.coefficient_0666_1896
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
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

theorem coefficient_0666_1896 :
    rowColumnCheck integerGrams directData pair0666 1896 = true :=
  row_decoded_column integerGrams directData pair0666 pair1896 1896 pair_query1896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair1896 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0666
    pair1896 10 51 39 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0666.permutations pair_query1896.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0666 pair1896 666 1896 217 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0666 pair_query1896
    holo_map217 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 63 51 69 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0709 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    63 39 51 156 3 5 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0733 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 63 10 156 3 15 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3456
    ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63 39 10 69 2 22 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3480 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0666_1994 :
    rowColumnCheck integerGrams directData pair0666 1994 = true :=
  row_decoded_column integerGrams directData pair0666 pair1994 1994 pair_query1994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0666 pair1994 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0666 pair1994 10 51 43 59 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0666.permutations
    pair_query1994.permutations (row_hnum_of_cached_queries integerGrams directData pair0666 pair1994 666 1994 217 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0666
    pair_query1994 holo_map217 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 59 51 141 3 5 16 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0713 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    59 43 51 84 2 3 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0729 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 59 10 84 2 22 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3460 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 59 43 10 141 3 15 13 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3476 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0667_0049 :
    rowColumnCheck integerGrams directData pair0667 49 = true :=
  row_decoded_column integerGrams directData pair0667 pair0049 49 pair_query0049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair0049 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0667 pair0049 10 52 0 49 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0667.permutations
    pair_query0049.permutations (row_hnum_of_cached_queries integerGrams directData pair0667 pair0049 667 49 153 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0667
    pair_query0049 holo_map153 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 49 52 204 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    49 0 52 85 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0719 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 49 10 85 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3484
    ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 0 10 204 2 15 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3533 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0420
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0667_0116 :
    rowColumnCheck integerGrams directData pair0667 116 = true :=
  row_decoded_column integerGrams directData pair0667 pair0116 116 pair_query0116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair0116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0667 pair0116 10 52 1 50 0 0 0 0 0 pair_query0667.permutations pair_query0116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0667 pair0116 667 116 153 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0667 pair_query0116 holo_map153 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    1 50 52 196 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 50 1 52 93 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0720 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 50 10 93 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 1 10 196 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_0667_0178 :
    rowColumnCheck integerGrams directData pair0667 178 = true :=
  row_decoded_column integerGrams directData pair0667 pair0178 178 pair_query0178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair0178 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0667 pair0178 10 52 2 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0667.permutations
    pair_query0178.permutations (row_hnum_of_cached_queries integerGrams directData pair0667 pair0178 667 178 153 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0667
    pair_query0178 holo_map153 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 47 52 68 1 12 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0672 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    47 2 52 221 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0717 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 47 10 221 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3486
    ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 2 10 68 1 18 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3531 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0722
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0667_0243 :
    rowColumnCheck integerGrams directData pair0667 243 = true :=
  row_decoded_column integerGrams directData pair0667 pair0243 243 pair_query0243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair0243 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0667 pair0243 10 52 3 48 0 0 0 0 0 pair_query0667.permutations pair_query0243.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0667 pair0243 667 243 153 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0667 pair_query0243 holo_map153 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    3 48 52 76 2 18 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 48 3 52 213 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0718 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 48 10 213 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query3226 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 3 10 76 2 15 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_0667_0432 :
    rowColumnCheck integerGrams directData pair0667 432 = true :=
  row_decoded_column integerGrams directData pair0667 pair0432 432 pair_query0432.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair0432 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0667 pair0432 10 52 6 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0667.permutations
    pair_query0432.permutations (row_hnum_of_cached_queries integerGrams directData pair0667 pair0432 667 432 153 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0667
    pair_query0432 holo_map153 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 51 52 64 1 22 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0676 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0918 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 51 6 52 217 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0721 ordered_query0454 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 51 10 217 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3490 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 51 6 10 64 1 28 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3535 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1152 (by decide +kernel) )) scalar063_00)

theorem coefficient_0667_0667 :
    rowColumnCheck integerGrams directData pair0667 667 = true :=
  row_decoded_column integerGrams directData pair0667 pair0667 667 pair_query0667.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair0667 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0667
    pair0667 10 52 10 52 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0667.permutations pair_query0667.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0667 pair0667 667 667 153 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0667 pair_query0667 holo_map153
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 52 52 0 0 10 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0722 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52
    10 52 153 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0722 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 52 10 153 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3494
    ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 10 10 0 0 52 10 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3536 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3494 (by decide +kernel) )) scalar063_06)

theorem coefficient_0667_0886 :
    rowColumnCheck integerGrams directData pair0667 886 = true :=
  row_decoded_column integerGrams directData pair0667 pair0886 886 pair_query0886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair0886 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0667 pair0886 10 52 14 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0667.permutations
    pair_query0886.permutations (row_hnum_of_cached_queries integerGrams directData pair0667 pair0886 667 886 153 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0667
    pair_query0886 holo_map153 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 53 52 4 1 22 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0684 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0918 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    53 14 52 157 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0723 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 53 10 157 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3498
    ordered_query3561 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 14 10 4 1 28 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3537 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1152
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0667_1089 :
    rowColumnCheck integerGrams directData pair0667 1089 = true :=
  row_decoded_column integerGrams directData pair0667 pair1089 1089 pair_query1089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair1089 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0667 pair1089 10 52 18 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0667.permutations
    pair_query1089.permutations (row_hnum_of_cached_queries integerGrams directData pair0667 pair1089 667 1089 153 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0667
    pair_query1089 holo_map153 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 54 52 70 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0688 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    54 18 52 223 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0724 ordered_query1258 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 18 54 10 223 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3502
    ordered_query3628 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 18 10 70 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3538 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0667_1405 :
    rowColumnCheck integerGrams directData pair0667 1405 = true :=
  row_decoded_column integerGrams directData pair0667 pair1405 1405 pair_query1405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair1405 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0667 pair1405 10 52 25 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0667.permutations
    pair_query1405.permutations (row_hnum_of_cached_queries integerGrams directData pair0667 pair1405 667 1405 153 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0667
    pair_query1405 holo_map153 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 55 52 102 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0695 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    55 25 52 255 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0725 ordered_query1727 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 25 55 10 255 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3509
    ordered_query3695 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 25 10 102 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3539 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0667_1672 :
    rowColumnCheck integerGrams directData pair0667 1672 = true :=
  row_decoded_column integerGrams directData pair0667 pair1672 1672 pair_query1672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair1672 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0667 pair1672 10 52 32 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0667.permutations
    pair_query1672.permutations (row_hnum_of_cached_queries integerGrams directData pair0667 pair1672 667 1672 153 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0667
    pair_query1672 holo_map153 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 56 52 100 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0702 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 56 32 52 253 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0726 ordered_query2196 mixed_map253 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 32 56 10 253 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3516 ordered_query3762 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    56 32 10 100 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3540 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0667_1835 :
    rowColumnCheck integerGrams directData pair0667 1835 = true :=
  row_decoded_column integerGrams directData pair0667 pair1835 1835 pair_query1835.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair1835 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0667 pair1835 10 52 37 59 0 0 0 0 0 pair_query0667.permutations pair_query1835.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0667 pair1835 667 1835 153 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0667 pair_query1835 holo_map153 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 37 59 52 205 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 59 37 52 84 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0729 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 59 10 84 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query3963
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 59 37 10 205 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3543 ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0667_1865 :
    rowColumnCheck integerGrams directData pair0667 1865 = true :=
  row_decoded_column integerGrams directData pair0667 pair1865 1865 pair_query1865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair1865 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0667 pair1865 10 52 38 60 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0667.permutations
    pair_query1865.permutations (row_hnum_of_cached_queries integerGrams directData pair0667 pair1865 667 1865 153 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0667
    pair_query1865 holo_map153 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 38 60 52 197 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0708 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    60 38 52 92 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0730 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 60 10 92 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3522
    ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 60 38 10 197 3 15 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3544 ordered_query2556 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0667_1890 :
    rowColumnCheck integerGrams directData pair0667 1890 = true :=
  row_decoded_column integerGrams directData pair0667 pair1890 1890 pair_query1890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair1890 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0667 pair1890 10 52 39 57 0 0 0 0 0 pair_query0667.permutations pair_query1890.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0667 pair1890 667 1890 153 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0667 pair_query1890 holo_map153 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 39 57 52 69 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0709 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 57 39 52 220 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 57 10 220 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3523 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 39 10 69 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3541 ordered_query2623 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0667_1918 :
    rowColumnCheck integerGrams directData pair0667 1918 = true :=
  row_decoded_column integerGrams directData pair0667 pair1918 1918 pair_query1918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0667 pair1918 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0667
    pair1918 10 52 40 58 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0667.permutations pair_query1918.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0667 pair1918 667 1918 153 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0667 pair_query1918 holo_map153
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 58 52 77 3 3 16 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0710 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 58 40 52 212 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0728 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 58 10 212 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3524 ordered_query3896
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 58 40 10 77 3 15 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3542 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_01)

theorem coefficient_0668_0182 :
    rowColumnCheck integerGrams directData pair0668 182 = true :=
  row_decoded_column integerGrams directData pair0668 pair0182 182 pair_query0182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair0182 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0668 pair0182 10 53 2 51 0 0 0 0 0 pair_query0668.permutations pair_query0182.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0668 pair0182 668 182 157 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0668 pair_query0182 holo_map157 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 51
    53 68 1 12 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 51 2 53 217 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0721 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 51 10 217 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 2 10 68 1 38 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1522 (by decide +kernel) )) scalar065_10)

theorem coefficient_0668_0307 :
    rowColumnCheck integerGrams directData pair0668 307 = true :=
  row_decoded_column integerGrams directData pair0668 pair0307 307 pair_query0307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair0307 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0668 pair0307 10 53 4 49 0 0 0 0 0 pair_query0668.permutations pair_query0307.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0668 pair0307 668 307 157 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0668 pair_query0307 holo_map157 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 49
    53 200 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 49 4 53 85 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0719 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 49 10 85 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 4 10 200 2 15 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0278
    mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_0668_0370 :
    rowColumnCheck integerGrams directData pair0668 370 = true :=
  row_decoded_column integerGrams directData pair0668 pair0370 370 pair_query0370.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair0370 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0668 pair0370 10 53 5 50 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0668.permutations
    pair_query0370.permutations (row_hnum_of_cached_queries integerGrams directData pair0668 pair0370 668 370 157 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0668
    pair_query0370 holo_map157 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 50 53 192 2 22 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    50 5 53 93 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0720 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 50 10 93 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3556
    ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 5 10 192 2 15 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3601 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0668_0428 :
    rowColumnCheck integerGrams directData pair0668 428 = true :=
  row_decoded_column integerGrams directData pair0668 pair0428 428 pair_query0428.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair0428 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0668 pair0428 10 53 6 47 0 0 0 0 0 pair_query0668.permutations pair_query0428.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0668 pair0428 668 428 157 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0668 pair_query0428 holo_map157 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 47
    53 64 1 22 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0888 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 47 6 53 221 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 47 10 221 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3557 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 6 10 64 1 18 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0752 (by decide +kernel) )) scalar065_10)

theorem coefficient_0668_0489 :
    rowColumnCheck integerGrams directData pair0668 489 = true :=
  row_decoded_column integerGrams directData pair0668 pair0489 489 pair_query0489.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair0489 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0668
    pair0489 10 53 7 48 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0668.permutations pair_query0489.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0668 pair0489 668 489 157 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0668 pair_query0489 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 48 53 72 2 22 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0677 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0622 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 48 7 53 213 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0718 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 48 10 213 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3558 ordered_query3226
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 7 10 72 2 15 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3599 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0447 (by decide +kernel) )) scalar056_06)

theorem coefficient_0668_0668 :
    rowColumnCheck integerGrams directData pair0668 668 = true :=
  row_decoded_column integerGrams directData pair0668 pair0668 668 pair_query0668.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair0668 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0668
    pair0668 10 53 10 53 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0668.permutations pair_query0668.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0668 pair0668 668 668 157 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0668 pair_query0668 holo_map157 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 53 53 0 0 10 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0723 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 10 53 157 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0723 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 53 10 157 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3561 ordered_query3561
    mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 10 10 0 0 53 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3604 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3561 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0668_0885 :
    rowColumnCheck integerGrams directData pair0668 885 = true :=
  row_decoded_column integerGrams directData pair0668 pair0885 885 pair_query0885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair0885 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0668
    pair0885 10 53 14 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0668.permutations pair_query0885.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0668 pair0885 668 885 157 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0668 pair_query0885 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 52 53 4 1 22 28 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0684 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0908 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 14 53 153 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0722 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 52 10 153 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3565 ordered_query3494
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 14 10 4 1 38 32 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1552 (by decide +kernel) )) scalar036_01)

theorem coefficient_0668_1894 :
    rowColumnCheck integerGrams directData pair0668 1894 = true :=
  row_decoded_column integerGrams directData pair0668 pair1894 1894 pair_query1894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair1894 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0668 pair1894 10 53 39 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0668.permutations
    pair_query1894.permutations (row_hnum_of_cached_queries integerGrams directData pair0668 pair1894 668 1894 157 3 5 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0668
    pair_query1894 holo_map157 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 61 53 69 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0709 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    61 39 53 216 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0731 ordered_query2666 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 39 61 10 216 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3590 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    61 39 10 69 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3612 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0656 (by decide +kernel) )) scalar056_02)

theorem coefficient_0668_1945 :
    rowColumnCheck integerGrams directData pair0668 1945 = true :=
  row_decoded_column integerGrams directData pair0668 pair1945 1945 pair_query1945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0668 pair1945 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0668
    pair1945 10 53 41 59 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0668.permutations pair_query1945.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0668 pair1945 668 1945 157 3 5 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0668 pair_query1945 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41 59 53 201 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0711 ordered_query4006 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 41 53 84 2 3 26 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0729 ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 59 10 84 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3592
    ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 59 41 10 201 3 15 13
    18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3610 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0669_0669 :
    rowColumnCheck integerGrams directData pair0669 669 = true :=
  row_decoded_column integerGrams directData pair0669 pair0669 669 pair_query0669.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0669 pair0669 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0669
    pair0669 10 54 10 54 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0669.permutations pair_query0669.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0669 pair0669 669 669 223 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0669 pair_query0669 holo_map223 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 54 54 0 0 10 54 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 54 10 54 223 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0724 ordered_query0724 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 10 54 10 223 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3628 ordered_query3628 mixed_map223
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 10 10 0 0 54 10 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3672 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3628 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0669_1087 :
    rowColumnCheck integerGrams directData pair0669 1087 = true :=
  row_decoded_column integerGrams directData pair0669 pair1087 1087 pair_query1087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0669 pair1087 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0669
    pair1087 10 54 18 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0669.permutations pair_query1087.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0669 pair1087 669 1087 223 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0669 pair_query1087 holo_map223
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 52 54 70 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0688 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 18 54 153 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0722 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 52 10 153 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3636 ordered_query3494
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 18 10 70 2 15 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3670 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0669_1225 :
    rowColumnCheck integerGrams directData pair0669 1225 = true :=
  row_decoded_column integerGrams directData pair0669 pair1225 1225 pair_query1225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0669 pair1225 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0669
    pair1225 10 54 21 49 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0669.permutations pair_query1225.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0669 pair1225 669 1225 223 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0669 pair_query1225 holo_map223
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 49 54 138 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0691 ordered_query3337 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 21 54 85 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0719 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 49 10 85 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3639 ordered_query3293 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 49 21 10 138 2 15 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3667 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0670_0670 :
    rowColumnCheck integerGrams directData pair0670 670 = true :=
  row_decoded_column integerGrams directData pair0670 pair0670 670 pair_query0670.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0670 pair0670 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0670
    pair0670 10 55 10 55 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0670.permutations pair_query0670.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0670 pair0670 670 670 255 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0670 pair_query0670 holo_map255 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 55 55 0 0 10 55 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 55 10 55 255 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0725 ordered_query0725 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 10 55 10 255 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3695 ordered_query3695 mixed_map255
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 10 10 0 0 55 10 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3740 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3695 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0670_1402 :
    rowColumnCheck integerGrams directData pair0670 1402 = true :=
  row_decoded_column integerGrams directData pair0670 pair1402 1402 pair_query1402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0670 pair1402 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0670
    pair1402 10 55 25 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0670.permutations pair_query1402.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0670 pair1402 670 1402 255 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0670 pair_query1402 holo_map255
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 25 52 55 102 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0695 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 25 55 153 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0722 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 52 10 153 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3710 ordered_query3494
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 25 10 102 2 15 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3737 ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0670_1519 :
    rowColumnCheck integerGrams directData pair0670 1519 = true :=
  row_decoded_column integerGrams directData pair0670 pair1519 1519 pair_query1519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0670 pair1519 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0670
    pair1519 10 55 28 49 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0670.permutations pair_query1519.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0670 pair1519 670 1519 255 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0670 pair_query1519 holo_map255
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 49 55 170 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0698 ordered_query3338 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 28 55 85 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0719 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 49 10 85 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3713 ordered_query3293 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 49 28 10 170 2 15 12 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3734 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0671_0671 :
    rowColumnCheck integerGrams directData pair0671 671 = true :=
  row_decoded_column integerGrams directData pair0671 pair0671 671 pair_query0671.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0671 pair0671 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0671
    pair0671 10 56 10 56 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0671.permutations pair_query0671.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0671 pair0671 671 671 253 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0671 pair_query0671 holo_map253 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 56 56 0 0 10 56 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 56 10 56 253 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0726 ordered_query0726 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 10 56 10 253 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3762 ordered_query3762 mixed_map253
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 10 10 0 0 56 10 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3808 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3762 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0671_1668 :
    rowColumnCheck integerGrams directData pair0671 1668 = true :=
  row_decoded_column integerGrams directData pair0671 pair1668 1668 pair_query1668.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0671 pair1668 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0671
    pair1668 10 56 32 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0671.permutations pair_query1668.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0671 pair1668 671 1668 253 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0671 pair_query1668 holo_map253
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 52 56 100 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0702 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52
    32 56 153 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0722 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 52 10 153 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3784
    ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 52 32 10 100 2 15 12 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3804 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0671_1764 :
    rowColumnCheck integerGrams directData pair0671 1764 = true :=
  row_decoded_column integerGrams directData pair0671 pair1764 1764 pair_query1764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0671 pair1764 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0671
    pair1764 10 56 35 49 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0671.permutations pair_query1764.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0671 pair1764 671 1764 253 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0671 pair_query1764 holo_map253
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 49 56 168 2 3 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0705 ordered_query3339 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49
    35 56 85 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0719 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 49 10 85 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3787
    ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 49 35 10 168 2 15 12 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3801 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0432 (by decide +kernel) )) scalar036_00)

theorem coefficient_0672_0193 :
    rowColumnCheck integerGrams directData pair0672 193 = true :=
  row_decoded_column integerGrams directData pair0672 pair0193 193 pair_query0193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair0193 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0672
    pair0193 10 57 2 62 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0672.permutations pair_query0193.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0672 pair0193 672 193 220 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0672 pair_query0193 holo_map220
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 62 57 68 1 12 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0672 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 2 57 152 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0732 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 62 10 152 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3821
    ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 2 10 68 1 9 2 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3881 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0362
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0672_0444 :
    rowColumnCheck integerGrams directData pair0672 444 = true :=
  row_decoded_column integerGrams directData pair0672 pair0444 444 pair_query0444.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair0444 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0672 pair0444 10 57 6 63 0 0 0 0 0 pair_query0672.permutations pair_query0444.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0672 pair0444 672 444 220 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0672 pair_query0444 holo_map220 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6
    63 57 64 1 22 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0899 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 63 6 57 156 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0733 ordered_query0459 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 6 63 10 156 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3825 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 6 10 64 1 9 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3882 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0392 (by decide +kernel) )) scalar065_10)

theorem coefficient_0672_0559 :
    rowColumnCheck integerGrams directData pair0672 559 = true :=
  row_decoded_column integerGrams directData pair0672 pair0559 559 pair_query0559.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair0559 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0672
    pair0559 10 57 8 59 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0672.permutations pair_query0559.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0672 pair0559 672 559 220 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0672 pair_query0559 holo_map220
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 59 57 136 1 12 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0678 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 8 57 84 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0729 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 59 10 84 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3827
    ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 8 10 136 1 9 2 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0362
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0672_0618 :
    rowColumnCheck integerGrams directData pair0672 618 = true :=
  row_decoded_column integerGrams directData pair0672 pair0618 618 pair_query0618.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair0618 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0672 pair0618 10 57 9 60 0 0 0 0 0 pair_query0672.permutations pair_query0618.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0672 pair0618 672 618 220 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0672 pair_query0618 holo_map220 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9
    60 57 128 1 22 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0899 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 60 9 57 92 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0730 ordered_query0660 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 9 60 10 92 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3828 ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 9 10 128 1 9 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0392 (by decide +kernel) )) scalar065_10)

theorem coefficient_0672_0672 :
    rowColumnCheck integerGrams directData pair0672 672 = true :=
  row_decoded_column integerGrams directData pair0672 pair0672 672 pair_query0672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair0672 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0672 pair0672 10 57 10 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0672.permutations
    pair_query0672.permutations (row_hnum_of_cached_queries integerGrams directData pair0672 pair0672 672 672 220 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0672
    pair_query0672 holo_map220 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 57 57 0 0 10 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0680 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0727 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 57 10 57 220 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0727 ordered_query0727 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 10 57 10 220 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3829 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 10 10 0 0 57 10 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3829 (by decide +kernel) )) scalar036_03)

theorem coefficient_0672_0729 :
    rowColumnCheck integerGrams directData pair0672 729 = true :=
  row_decoded_column integerGrams directData pair0672 pair0729 729 pair_query0729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair0729 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0672 pair0729 10 57 11 58 0 0 0 0 0 pair_query0672.permutations pair_query0729.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0672 pair0729 672 729 220 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0672 pair_query0729 holo_map220 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 58 57 8 1 22 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0899 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 58 11 57 212 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0728 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 11 58 10 212 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3830 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 11 10 8 1 9 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0392 (by decide +kernel) )) scalar065_10)

theorem coefficient_0672_0894 :
    rowColumnCheck integerGrams directData pair0672 894 = true :=
  row_decoded_column integerGrams directData pair0672 pair0894 894 pair_query0894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair0894 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0672 pair0894 10 57 14 61 0 0 0 0 0 pair_query0672.permutations pair_query0894.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0672 pair0894 672 894 220 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0672 pair_query0894 holo_map220 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 61 57 4 1 22 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0899 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 61 14 57 216 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0731 ordered_query0995 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 14 61 10 216 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3833 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 14 10 4 1 9 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0392 (by decide +kernel) )) scalar065_10)

theorem coefficient_0672_1885 :
    rowColumnCheck integerGrams directData pair0672 1885 = true :=
  row_decoded_column integerGrams directData pair0672 pair1885 1885 pair_query1885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair1885 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0672 pair1885 10 57 39 52 0 0 0 0 0 pair_query0672.permutations pair_query1885.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0672 pair1885 672 1885 220 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0672 pair_query1885 holo_map220 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    39 52 57 69 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0709 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 52 39 57 153 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0722 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 52 10 153 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3858 ordered_query3494 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 52 39 10 69 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3871
    ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0672_1960 :
    rowColumnCheck integerGrams directData pair0672 1960 = true :=
  row_decoded_column integerGrams directData pair0672 pair1960 1960 pair_query1960.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0672 pair1960 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0672 pair1960 10 57 42 49 0 0 0 0 0 pair_query0672.permutations pair_query1960.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0672 pair1960 672 1960 220 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0672 pair_query1960 holo_map220 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    42 49 57 137 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0712 ordered_query3340 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 49 42 57 85 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0719 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 42 49 10 85 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3861 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 49 42 10 137 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3868 ordered_query2824 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0673_0257 :
    rowColumnCheck integerGrams directData pair0673 257 = true :=
  row_decoded_column integerGrams directData pair0673 pair0257 257 pair_query0257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair0257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0673 pair0257 10 58 3 62 0 0 0 0 0 pair_query0673.permutations pair_query0257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0673 pair0257 673 257 212 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0673 pair_query0257 holo_map212 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3
    62 58 76 2 18 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 62 3 58 152 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0732 ordered_query0259 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3 62 10 152 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query4164
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 3 10 76 2 7 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3948 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_0673_0504 :
    rowColumnCheck integerGrams directData pair0673 504 = true :=
  row_decoded_column integerGrams directData pair0673 pair0504 504 pair_query0504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair0504 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0673
    pair0504 10 58 7 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0673.permutations pair_query0504.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0673 pair0504 673 504 212 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0673 pair_query0504
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 63 58 72 2 22 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0677 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    63 7 58 156 3 5 4 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0733 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 63 10 156 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3893
    ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 7 10 72 2 7 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3949 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0673_0560 :
    rowColumnCheck integerGrams directData pair0673 560 = true :=
  row_decoded_column integerGrams directData pair0673 pair0560 560 pair_query0560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair0560 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0673 pair0560 10 58 8 60 0 0 0 0 0 pair_query0673.permutations pair_query0560.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0673 pair0560 673 560 212 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0673 pair_query0560 holo_map212 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8
    60 58 136 1 12 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 60 8 58 92 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0730 ordered_query0594 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 8 60 10 92 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3894 ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 8 10 136 1 29 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3946 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1162 (by decide +kernel) )) scalar065_10)

theorem coefficient_0673_0617 :
    rowColumnCheck integerGrams directData pair0673 617 = true :=
  row_decoded_column integerGrams directData pair0673 pair0617 617 pair_query0617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair0617 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0673
    pair0617 10 58 9 59 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0673.permutations pair_query0617.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0673 pair0617 673 617 212 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0673 pair_query0617
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 59 58 128 1 22 29 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0679 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0909 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    59 9 58 84 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0729 ordered_query0661 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 9 59 10 84 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3895 ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 59 9 10 128 1 39 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3945 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1592 (by decide +kernel) )) scalar036_01)

theorem coefficient_0673_0673 :
    rowColumnCheck integerGrams directData pair0673 673 = true :=
  row_decoded_column integerGrams directData pair0673 pair0673 673 pair_query0673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair0673 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0673
    pair0673 10 58 10 58 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0673.permutations pair_query0673.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0673 pair0673 673 673 212 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0673 pair_query0673 holo_map212
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 58 58 0 0 10 58 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 58
    10 58 212 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0728 ordered_query0728 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 58 10 212 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3896
    ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 10 10 0 0 58 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3944 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3896 (by decide +kernel) )) scalar056_13)

theorem coefficient_0673_0728 :
    rowColumnCheck integerGrams directData pair0673 728 = true :=
  row_decoded_column integerGrams directData pair0673 pair0728 728 pair_query0728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair0728 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0673 pair0728 10 58 11 57 0 0 0 0 0 pair_query0673.permutations pair_query0728.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0673 pair0728 673 728 212 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0673 pair_query0728 holo_map212 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 57 58 8 1 22 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0889 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 57 11 58 220 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0727 ordered_query0795 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 11 57 10 220 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3897 ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 11 10 8 1 19 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3943 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0792 (by decide +kernel) )) scalar065_10)

theorem coefficient_0673_0946 :
    rowColumnCheck integerGrams directData pair0673 946 = true :=
  row_decoded_column integerGrams directData pair0673 pair0946 946 pair_query0946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair0946 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0673 pair0946 10 58 15 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0673.permutations
    pair_query0946.permutations (row_hnum_of_cached_queries integerGrams directData pair0673 pair0946 673 946 212 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0673
    pair_query0946 holo_map212 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 61 58 12 2 22 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    61 15 58 216 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0731 ordered_query1063 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 15 61 10 216 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3901 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    61 15 10 12 2 7 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3947 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0223 (by decide +kernel) )) scalar056_02)

theorem coefficient_0673_1912 :
    rowColumnCheck integerGrams directData pair0673 1912 = true :=
  row_decoded_column integerGrams directData pair0673 pair1912 1912 pair_query1912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair1912 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0673
    pair1912 10 58 40 52 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0673.permutations pair_query1912.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0673 pair1912 673 1912 212 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0673 pair_query1912
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 40 52 58 77 3 3 15 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0710 ordered_query3542 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    52 40 58 153 2 3 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0722 ordered_query2738 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 40 52 10 153 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3926
    ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 52 40 10 77 3 16 10 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3938 ordered_query2690 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0673_1961 :
    rowColumnCheck integerGrams directData pair0673 1961 = true :=
  row_decoded_column integerGrams directData pair0673 pair1961 1961 pair_query1961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0673 pair1961 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0673 pair1961 10 58 42 50 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0673.permutations
    pair_query1961.permutations (row_hnum_of_cached_queries integerGrams directData pair0673 pair1961 673 1961 212 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0673
    pair_query1961 holo_map212 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 50 58 137 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0712 ordered_query3408 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    50 42 58 93 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0720 ordered_query2872 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 42 50 10 93 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3928
    ordered_query3360 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 50 42 10 137 2 26 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3936 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0674_0062 :
    rowColumnCheck integerGrams directData pair0674 62 = true :=
  row_decoded_column integerGrams directData pair0674 pair0062 62 pair_query0062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair0062 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0674 pair0062 10 59 0 62 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0674.permutations
    pair_query0062.permutations (row_hnum_of_cached_queries integerGrams directData pair0674 pair0062 674 62 84 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0674
    pair_query0062 holo_map084 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 62 59 204 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    62 0 59 152 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0732 ordered_query0059 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 0 62 10 152 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3953 ordered_query4164 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 59 62 0 10 204 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4015 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_0674_0321 :
    rowColumnCheck integerGrams directData pair0674 321 = true :=
  row_decoded_column integerGrams directData pair0674 pair0321 321 pair_query0321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair0321 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0674 pair0321 10 59 4 63 0 0 0 0 0 pair_query0674.permutations pair_query0321.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0674 pair0321 674 321 84 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0674 pair_query0321 holo_map084 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4
    63 59 200 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 63 4 59 156 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0733 ordered_query0327 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 4 63 10 156 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3957 ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 4 10 200 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4016 ordered_query0278 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0674_0557 :
    rowColumnCheck integerGrams directData pair0674 557 = true :=
  row_decoded_column integerGrams directData pair0674 pair0557 557 pair_query0557.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair0557 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0674 pair0557 10 59 8 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0674.permutations
    pair_query0557.permutations (row_hnum_of_cached_queries integerGrams directData pair0674 pair0557 674 557 84 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0674
    pair_query0557 holo_map084 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 57 59 136 1 12 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    57 8 59 220 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0727 ordered_query0595 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 8 57 10 220 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3961
    ordered_query3829 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 8 10 136 1 19 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4010 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0762
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0674_0616 :
    rowColumnCheck integerGrams directData pair0674 616 = true :=
  row_decoded_column integerGrams directData pair0674 pair0616 616 pair_query0616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair0616 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0674 pair0616 10 59 9 58 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0674.permutations
    pair_query0616.permutations (row_hnum_of_cached_queries integerGrams directData pair0674 pair0616 674 616 84 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0674
    pair_query0616 holo_map084 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 58 59 128 1 22 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0679 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0919 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 58 9 59 212 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0728 ordered_query0662 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 9 58 10 212 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3962 ordered_query3896 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 59 58 9 10 128 1 29 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4011 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1192 (by decide +kernel) )) scalar063_00)

theorem coefficient_0674_0674 :
    rowColumnCheck integerGrams directData pair0674 674 = true :=
  row_decoded_column integerGrams directData pair0674 pair0674 674 pair_query0674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair0674 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0674
    pair0674 10 59 10 59 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0674.permutations pair_query0674.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0674 pair0674 674 674 84 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0674 pair_query0674 holo_map084 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 59 59 0 0 10 59 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0729 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 10 59 84 2 3 3 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0729 ordered_query0729 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 10 59 10 84 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3963
    ordered_query3963 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 10 10 0 0 59 10 67
    1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4012 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3963 (by decide +kernel) )) scalar063_06)

theorem coefficient_0674_0731 :
    rowColumnCheck integerGrams directData pair0674 731 = true :=
  row_decoded_column integerGrams directData pair0674 pair0731 731 pair_query0731.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair0731 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0674 pair0731 10 59 11 60 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0674.permutations
    pair_query0731.permutations (row_hnum_of_cached_queries integerGrams directData pair0674 pair0731 674 731 84 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0674
    pair_query0731 holo_map084 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 60 59 8 1 22 39 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0681 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0919 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    60 11 59 92 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0730 ordered_query0796 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 11 60 10 92 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3964
    ordered_query4030 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 11 10 8 1 29 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4013 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1192
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0674_0787 :
    rowColumnCheck integerGrams directData pair0674 787 = true :=
  row_decoded_column integerGrams directData pair0674 pair0787 787 pair_query0787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair0787 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0674 pair0787 10 59 12 61 0 0 0 0 0 pair_query0674.permutations pair_query0787.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0674 pair0787 674 787 84 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0674 pair_query0787 holo_map084 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 61 59 140 2 21 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 61 12 59 216 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0731 ordered_query0863 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 12 61 10 216 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3965 ordered_query4097 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 12 10 140 2 7 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4014 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0674_1240 :
    rowColumnCheck integerGrams directData pair0674 1240 = true :=
  row_decoded_column integerGrams directData pair0674 pair1240 1240 pair_query1240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1240 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0674 pair1240 10 59 21 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0674.permutations
    pair_query1240.permutations (row_hnum_of_cached_queries integerGrams directData pair0674 pair1240 674 1240 84 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0674
    pair_query1240 holo_map084 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 64 59 138 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0691 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    64 21 59 222 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0734 ordered_query1466 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 21 64 10 222 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3974
    ordered_query4298 mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 21 10 138 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4017 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0674_1535 :
    rowColumnCheck integerGrams directData pair0674 1535 = true :=
  row_decoded_column integerGrams directData pair0674 pair1535 1535 pair_query1535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1535 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0674 pair1535 10 59 28 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0674.permutations
    pair_query1535.permutations (row_hnum_of_cached_queries integerGrams directData pair0674 pair1535 674 1535 84 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0674
    pair_query1535 holo_map084 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 28 65 59 170 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0698 ordered_query4414 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    65 28 59 254 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0735 ordered_query1935 mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 28 65 10 254 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3981
    ordered_query4365 mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 65 28 10 170 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4018 ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0674_1781 :
    rowColumnCheck integerGrams directData pair0674 1781 = true :=
  row_decoded_column integerGrams directData pair0674 pair1781 1781 pair_query1781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1781 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0674 pair1781 10 59 35 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0674.permutations
    pair_query1781.permutations (row_hnum_of_cached_queries integerGrams directData pair0674 pair1781 674 1781 84 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0674
    pair_query1781 holo_map084 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 66 59 168 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0705 ordered_query4481 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 66 35 59 252 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0736 ordered_query2404 First066Data.first066_mixed_map252
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 35 66 10 252 4 3 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3988 ordered_query4432 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 59 66 35 10 168 2 7 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4019 ordered_query2355
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208 (by decide +kernel) )) scalar063_05)

theorem coefficient_0674_1828 :
    rowColumnCheck integerGrams directData pair0674 1828 = true :=
  row_decoded_column integerGrams directData pair0674 pair1828 1828 pair_query1828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1828 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0674 pair1828 10 59 37 52 0 0 0 0 0 pair_query0674.permutations pair_query1828.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0674 pair1828 674 1828 84 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0674 pair_query1828 holo_map084 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    37 52 59 205 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0707 ordered_query3543 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 52 37 59 153 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0722 ordered_query2538 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 37 52 10 153 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3990 ordered_query3494 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 52 37 10 205 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4005
    ordered_query2489 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0674_1939 :
    rowColumnCheck integerGrams directData pair0674 1939 = true :=
  row_decoded_column integerGrams directData pair0674 pair1939 1939 pair_query1939.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1939 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0674
    pair1939 10 59 41 53 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0674.permutations pair_query1939.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0674 pair1939 674 1939 84 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0674 pair_query1939 holo_map084 holo_dim2
    holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 41 53 59 201 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0711 ordered_query3610 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 53 41 59 157 3 5 15 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0723 ordered_query2806 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 41 53 10 157 3 16 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3994 ordered_query3561
    mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 53 41 10 201 3 16 13 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4006 ordered_query2757 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0674_1958 :
    rowColumnCheck integerGrams directData pair0674 1958 = true :=
  row_decoded_column integerGrams directData pair0674 pair1958 1958 pair_query1958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0674 pair1958 10 59 42 47 0 0 0 0 0 pair_query0674.permutations pair_query1958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0674 pair1958 674 1958 84 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0674 pair_query1958 holo_map084 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    42 47 59 137 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0712 ordered_query3208 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 47 42 59 221 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0717 ordered_query2873 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 42 47 10 221 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3995 ordered_query3159 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 47 42 10 137 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4000 ordered_query2824 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0674_1986 :
    rowColumnCheck integerGrams directData pair0674 1986 = true :=
  row_decoded_column integerGrams directData pair0674 pair1986 1986 pair_query1986.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1986 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0674 pair1986 10 59 43 51 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0674.permutations
    pair_query1986.permutations (row_hnum_of_cached_queries integerGrams directData pair0674 pair1986 674 1986 84 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0674
    pair_query1986 holo_map084 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 43 51 59 141 3 5 15 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0713 ordered_query3476 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    51 43 59 217 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0721 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 51 10 217 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3996 ordered_query3427 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    51 43 10 141 3 16 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4004 ordered_query2891 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0301 (by decide +kernel) )) scalar063_02)

theorem coefficient_0675_0128 :
    rowColumnCheck integerGrams directData pair0675 128 = true :=
  row_decoded_column integerGrams directData pair0675 pair0128 128 pair_query0128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0128 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0675 pair0128 10 60 1 62 0 0 0 0 0 pair_query0675.permutations pair_query0128.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0675 pair0128 675 128 92 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0128 holo_map092 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 62
    60 196 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 62 1 60 152 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0732 ordered_query0127 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 1 62 10 152 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4021 ordered_query4164
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 1 10 196 2 7 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4082 ordered_query0077 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) )) scalar065_10)

theorem coefficient_0675_0383 :
    rowColumnCheck integerGrams directData pair0675 383 = true :=
  row_decoded_column integerGrams directData pair0675 pair0383 383 pair_query0383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0383 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0675 pair0383 10 60 5 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0675.permutations
    pair_query0383.permutations (row_hnum_of_cached_queries integerGrams directData pair0675 pair0383 675 383 92 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0675
    pair_query0383 holo_map092 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 63 60 192 2 22 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    63 5 60 156 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0733 ordered_query0395 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 5 63 10 156 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4025
    ordered_query4231 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 5 10 192 2 7 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4083 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223
    (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
