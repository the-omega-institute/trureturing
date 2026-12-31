/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch008.coefficient_0495_1134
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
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

theorem coefficient_0495_1134 :
    rowColumnCheck integerGrams directData pair0495 1134 = true :=
  row_decoded_column integerGrams directData pair0495 pair1134 1134 pair_query1134.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0495 pair1134 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0495
    pair1134 7 54 19 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0495.permutations pair_query1134.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0495 pair1134 495 1134 151 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0495 pair_query1134 holo_map151
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 51 54 6 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0488 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 19 54 145 2 2 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0520 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0061
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 51 7 145 2 14 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3637 ordered_query3424 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0403 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 19 7 6 2 15 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3669 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0495_1180 :
    rowColumnCheck integerGrams directData pair0495 1180 = true :=
  row_decoded_column integerGrams directData pair0495 pair1180 1180 pair_query1180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0495 pair1180 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0495
    pair1180 7 54 20 50 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0495.permutations pair_query1180.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0495 pair1180 495 1180 151 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0495 pair_query1180 holo_map151
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 50 54 130 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0489 ordered_query3404 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50 20 54 21 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0519 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 50 7 21 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3638 ordered_query3357 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 50 20 7 130 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3668 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0496_0496 :
    rowColumnCheck integerGrams directData pair0496 496 = true :=
  row_decoded_column integerGrams directData pair0496 pair0496 496 pair_query0496.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0496 pair0496 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0496
    pair0496 7 55 7 55 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0496.permutations pair_query0496.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0496 pair0496 496 496 183 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0496 pair_query0496 holo_map183 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 55 55 0 0 7 55 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 55 7 55 183 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0524 ordered_query0524 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 7 55 7 183 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3692 ordered_query3692 mixed_map183
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 7 7 0 0 55 7 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3740 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3692 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0496_1442 :
    rowColumnCheck integerGrams directData pair0496 1442 = true :=
  row_decoded_column integerGrams directData pair0496 pair1442 1442 pair_query1442.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0496 pair1442 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0496
    pair1442 7 55 26 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0496.permutations pair_query1442.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0496 pair1442 496 1442 183 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0496 pair_query1442 holo_map183
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 51 55 38 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0495 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 26 55 145 2 2 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0520 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 51 7 145 2 15 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3711 ordered_query3424 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 26 7 38 2 15 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3736 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0496_1481 :
    rowColumnCheck integerGrams directData pair0496 1481 = true :=
  row_decoded_column integerGrams directData pair0496 pair1481 1481 pair_query1481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0496 pair1481 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0496
    pair1481 7 55 27 50 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0496.permutations pair_query1481.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0496 pair1481 496 1481 183 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0496 pair_query1481 holo_map183
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 50 55 162 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0496 ordered_query3405 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50 27 55 21 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0519 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 50 7 21 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3712 ordered_query3357 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 50 27 7 162 2 15 11 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3735 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0497_0497 :
    rowColumnCheck integerGrams directData pair0497 497 = true :=
  row_decoded_column integerGrams directData pair0497 pair0497 497 pair_query0497.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0497 pair0497 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0497
    pair0497 7 56 7 56 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0497.permutations pair_query0497.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0497 pair0497 497 497 181 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0497 pair_query0497 holo_map181 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 56 56 0 0 7 56 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 56 7 56 181 4 0 0 6 1
    1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0525 ordered_query0525 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 7 56 7 181 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3759 ordered_query3759 mixed_map181
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 7 7 0 0 56 7 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3808 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3759 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0497_1701 :
    rowColumnCheck integerGrams directData pair0497 1701 = true :=
  row_decoded_column integerGrams directData pair0497 pair1701 1701 pair_query1701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0497 pair1701 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0497
    pair1701 7 56 33 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0497.permutations pair_query1701.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0497 pair1701 497 1701 181 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0497 pair_query1701 holo_map181
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 51 56 36 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0502 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51
    33 56 145 2 2 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0520 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 51 7 145 2 16 11 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3785
    ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 51 33 7 36 2 15 13 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3803 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0497_1733 :
    rowColumnCheck integerGrams directData pair0497 1733 = true :=
  row_decoded_column integerGrams directData pair0497 pair1733 1733 pair_query1733.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0497 pair1733 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0497
    pair1733 7 56 34 50 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0497.permutations pair_query1733.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0497 pair1733 497 1733 181 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0497 pair_query1733 holo_map181
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 50 56 160 2 2 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0503 ordered_query3406 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50
    34 56 21 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0519 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 50 7 21 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3786
    ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 50 34 7 160 2 15 11 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3802 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0431 (by decide +kernel) )) scalar036_00)

theorem coefficient_0498_0256 :
    rowColumnCheck integerGrams directData pair0498 256 = true :=
  row_decoded_column integerGrams directData pair0498 pair0256 256 pair_query0256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair0256 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0498
    pair0256 7 57 3 61 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0498.permutations pair_query0256.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0498 pair0256 498 256 148 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0498 pair_query0256 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 61 57 4 1 13 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0472 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0539 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 3 57 144 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0530 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 61 7 144 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3822
    ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 3 7 4 1 9 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0363 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0498_0318 :
    rowColumnCheck integerGrams directData pair0498 318 = true :=
  row_decoded_column integerGrams directData pair0498 pair0318 318 pair_query0318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair0318 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0498
    pair0318 7 57 4 60 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0498.permutations pair_query0318.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0498 pair0318 498 318 148 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0498 pair_query0318 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 60 57 128 1 11 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0473 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 4 57 20 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0529 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 60 7 20 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3823
    ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 4 7 128 1 9 1 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0361
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0498_0379 :
    rowColumnCheck integerGrams directData pair0498 379 = true :=
  row_decoded_column integerGrams directData pair0498 pair0379 379 pair_query0379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair0379 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0498 pair0379 7 57 5 59 0 0 0 0 0 pair_query0498.permutations pair_query0379.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0498 pair0379 498 379 148 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0498 pair_query0379 holo_map148 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5
    59 57 136 1 31 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 59 5 57 28 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0528 ordered_query0392 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 5 59 7 28 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3824 ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 5 7 136 1 9 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )) scalar065_10)

theorem coefficient_0498_0439 :
    rowColumnCheck integerGrams directData pair0498 439 = true :=
  row_decoded_column integerGrams directData pair0498 pair0439 439 pair_query0439.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair0439 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0498 pair0439 7 57 6 58 0 0 0 0 0 pair_query0498.permutations pair_query0439.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0498 pair0439 498 439 148 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0498 pair_query0439 holo_map148 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    58 57 8 1 31 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 58 6 57 156 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0527 ordered_query0459 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0074
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 6 58 7 156 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3825 ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 6 7 8 1 9 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0381 (by decide +kernel) )) scalar065_10)

theorem coefficient_0498_0498 :
    rowColumnCheck integerGrams directData pair0498 498 = true :=
  row_decoded_column integerGrams directData pair0498 pair0498 498 pair_query0498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair0498 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0498 pair0498 7 57 7 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0498.permutations
    pair_query0498.permutations (row_hnum_of_cached_queries integerGrams directData pair0498 pair0498 498 498 148 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0498
    pair_query0498 holo_map148 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 57 57 0 0 7 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0476 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0526 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 57 7 57 148 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0526 ordered_query0526 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 7 57 7 148 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3826 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 7 7 0 0 57 7 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3826 (by decide +kernel) )) scalar036_03)

theorem coefficient_0498_0734 :
    rowColumnCheck integerGrams directData pair0498 734 = true :=
  row_decoded_column integerGrams directData pair0498 pair0734 734 pair_query0734.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair0734 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0498 pair0734 7 57 11 63 0 0 0 0 0 pair_query0498.permutations pair_query0734.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0498 pair0734 498 734 148 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0498 pair_query0734 holo_map148 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 63
    57 64 1 33 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1339 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 63 11 57 212 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0532 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 11 63 7 212 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3830 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 11 7 64 1 9 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3882 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0498_0947 :
    rowColumnCheck integerGrams directData pair0498 947 = true :=
  row_decoded_column integerGrams directData pair0498 pair0947 947 pair_query0947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair0947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0498 pair0947 7 57 15 62 0 0 0 0 0 pair_query0498.permutations pair_query0947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0498 pair0947 498 947 148 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0498 pair_query0947 holo_map148 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 62
    57 68 1 23 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0939 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 62 15 57 208 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0531 ordered_query1062 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 15 62 7 208 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3834 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 15 7 68 1 9 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3881 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0393 (by decide +kernel) )) scalar065_10)

theorem coefficient_0498_1911 :
    rowColumnCheck integerGrams directData pair0498 1911 = true :=
  row_decoded_column integerGrams directData pair0498 pair1911 1911 pair_query1911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair1911 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0498 pair1911 7 57 40 51 0 0 0 0 0 pair_query0498.permutations pair_query1911.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0498 pair1911 498 1911 148 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0498 pair_query1911 holo_map148 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    40 51 57 5 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0509 ordered_query3474 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 51 40 57 145 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0520 ordered_query2737 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 40 51 7 145 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3859 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 51 40 7 5 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3870 ordered_query2687 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0498_1936 :
    rowColumnCheck integerGrams directData pair0498 1936 = true :=
  row_decoded_column integerGrams directData pair0498 pair1936 1936 pair_query1936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0498 pair1936 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0498 pair1936 7 57 41 50 0 0 0 0 0 pair_query0498.permutations pair_query1936.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0498 pair1936 498 1936 148 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0498 pair_query1936 holo_map148 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    41 50 57 129 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0510 ordered_query3407 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 50 41 57 21 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0519 ordered_query2804 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 41 50 7 21 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3860 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 50 41 7 129 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3869 ordered_query2754 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0499_0192 :
    rowColumnCheck integerGrams directData pair0499 192 = true :=
  row_decoded_column integerGrams directData pair0499 pair0192 192 pair_query0192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair0192 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0499 pair0192 7 58 2 61 0 0 0 0 0 pair_query0499.permutations pair_query0192.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0499 pair0192 499 192 156 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0499 pair_query0192 holo_map156 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    61 58 12 2 19 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 61 2 58 144 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0530 ordered_query0192 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2 61 7 144 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3888 ordered_query4094
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 2 7 12 2 7 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3947 ordered_query0141 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_0499_0317 :
    rowColumnCheck integerGrams directData pair0499 317 = true :=
  row_decoded_column integerGrams directData pair0499 pair0317 317 pair_query0317.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair0317 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0499 pair0317 7 58 4 59 0 0 0 0 0 pair_query0499.permutations pair_query0317.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0499 pair0317 499 317 156 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0499 pair_query0317 holo_map156 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4
    59 58 128 1 11 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0469 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 59 4 58 28 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0528 ordered_query0326 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 4 59 7 28 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3890 ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 4 7 128 1 39 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3945 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1561 (by decide +kernel) )) scalar065_10)

theorem coefficient_0499_0380 :
    rowColumnCheck integerGrams directData pair0499 380 = true :=
  row_decoded_column integerGrams directData pair0499 pair0380 380 pair_query0380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair0380 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0499
    pair0380 7 58 5 60 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0499.permutations pair_query0380.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0499 pair0380 499 380 156 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0499 pair_query0380
    holo_map156 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 60 58 136 1 31 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0474 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    60 5 58 20 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0529 ordered_query0393 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 5 60 7 20 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3891 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 60 5 7 136 1 29 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3946 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1181 (by decide +kernel) )) scalar036_01)

theorem coefficient_0499_0438 :
    rowColumnCheck integerGrams directData pair0499 438 = true :=
  row_decoded_column integerGrams directData pair0499 pair0438 438 pair_query0438.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair0438 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0499 pair0438 7 58 6 57 0 0 0 0 0 pair_query0499.permutations pair_query0438.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0499 pair0438 499 438 156 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0499 pair_query0438 holo_map156 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    57 58 8 1 31 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1249 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 57 6 58 148 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0526 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0039
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 57 7 148 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3892 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 6 7 8 1 19 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3943 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0781 (by decide +kernel) )) scalar065_10)

theorem coefficient_0499_0499 :
    rowColumnCheck integerGrams directData pair0499 499 = true :=
  row_decoded_column integerGrams directData pair0499 pair0499 499 pair_query0499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair0499 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0499
    pair0499 7 58 7 58 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0499.permutations pair_query0499.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0499 pair0499 499 499 156 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0499 pair_query0499 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 58 58 0 0 7 58 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 58 7
    58 156 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0527 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 58 7 156 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3893
    ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 7 7 0 0 58 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3944 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3893 (by decide +kernel) )) scalar056_13)

theorem coefficient_0499_0678 :
    rowColumnCheck integerGrams directData pair0499 678 = true :=
  row_decoded_column integerGrams directData pair0499 pair0678 678 pair_query0678.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair0678 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0499
    pair0678 7 58 10 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0499.permutations pair_query0678.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0499 pair0678 499 678 156 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0499 pair_query0678 holo_map156
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 63 58 72 2 27 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0479 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 63 10 58 212 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0532 ordered_query0728 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 63 7 212 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3896 ordered_query4228
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 10 7 72 2 7 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3949 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) )) scalar056_06)

theorem coefficient_0499_0895 :
    rowColumnCheck integerGrams directData pair0499 895 = true :=
  row_decoded_column integerGrams directData pair0499 pair0895 895 pair_query0895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair0895 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0499 pair0895 7 58 14 62 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0499.permutations
    pair_query0895.permutations (row_hnum_of_cached_queries integerGrams directData pair0499 pair0895 499 895 156 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0499
    pair_query0895 holo_map156 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 62 58 76 2 23 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    62 14 58 208 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0531 ordered_query0996 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 14 62 7 208 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3900 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    62 14 7 76 2 7 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3948 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0222 (by decide +kernel) )) scalar056_02)

theorem coefficient_0499_1884 :
    rowColumnCheck integerGrams directData pair0499 1884 = true :=
  row_decoded_column integerGrams directData pair0499 pair1884 1884 pair_query1884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair1884 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0499 pair1884 7 58 39 51 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0499.permutations
    pair_query1884.permutations (row_hnum_of_cached_queries integerGrams directData pair0499 pair1884 499 1884 156 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0499
    pair_query1884 holo_map156 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 51 58 13 3 4 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0508 ordered_query3475 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    51 39 58 145 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0520 ordered_query2671 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 39 51 7 145 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3925
    ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 51 39 7 13 3 16 9 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3937 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0499_1935 :
    rowColumnCheck integerGrams directData pair0499 1935 = true :=
  row_decoded_column integerGrams directData pair0499 pair1935 1935 pair_query1935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0499 pair1935 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0499
    pair1935 7 58 41 49 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0499.permutations pair_query1935.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0499 pair1935 499 1935 156 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0499 pair_query1935
    holo_map156 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 49 58 129 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0510 ordered_query3341 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    49 41 58 29 3 4 15 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0518 ordered_query2805 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 41 49 7 29 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3927
    ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 49 41 7 129 2 27 11 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3935 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0500_0127 :
    rowColumnCheck integerGrams directData pair0500 127 = true :=
  row_decoded_column integerGrams directData pair0500 pair0127 127 pair_query0127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair0127 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0500 pair0127 7 59 1 61 0 0 0 0 0 pair_query0500.permutations pair_query0127.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0500 pair0127 500 127 28 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0500 pair_query0127 holo_map028 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 61
    59 140 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 61 1 59 144 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0530 ordered_query0126 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 1 61 7 144 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3954 ordered_query4094
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 1 7 140 2 7 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4014 ordered_query0074 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_0500_0316 :
    rowColumnCheck integerGrams directData pair0500 316 = true :=
  row_decoded_column integerGrams directData pair0500 pair0316 316 pair_query0316.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair0316 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0500 pair0316 7 59 4 58 0 0 0 0 0 pair_query0500.permutations pair_query0316.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0500 pair0316 500 316 28 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0500 pair_query0316 holo_map028 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 58
    59 128 1 11 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0479 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 58 4 59 156 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0527 ordered_query0327 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 4 58 7 156 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3957 ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 4 7 128 1 29 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4011 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1161 (by decide +kernel) )) scalar065_10)

theorem coefficient_0500_0377 :
    rowColumnCheck integerGrams directData pair0500 377 = true :=
  row_decoded_column integerGrams directData pair0500 pair0377 377 pair_query0377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair0377 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0500 pair0377 7 59 5 57 0 0 0 0 0 pair_query0500.permutations pair_query0377.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0500 pair0377 500 377 28 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0500 pair_query0377 holo_map028 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 57
    59 136 1 31 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1249 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 57 5 59 148 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0526 ordered_query0394 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 5 57 7 148 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3958 ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 5 7 136 1 19 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4010 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0781 (by decide +kernel) )) scalar065_10)

theorem coefficient_0500_0441 :
    rowColumnCheck integerGrams directData pair0500 441 = true :=
  row_decoded_column integerGrams directData pair0500 pair0441 441 pair_query0441.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair0441 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0500
    pair0441 7 59 6 60 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0500.permutations pair_query0441.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0500 pair0441 500 441 28 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0500 pair_query0441 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 60 59 8 1 31 39 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0475 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 6 59 20 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0529 ordered_query0461 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 6 60 7 20 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3959
    ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 6 7 8 1 29 21 40 1
    1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4013 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1181
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0500_0500 :
    rowColumnCheck integerGrams directData pair0500 500 = true :=
  row_decoded_column integerGrams directData pair0500 pair0500 500 pair_query0500.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair0500 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0500
    pair0500 7 59 7 59 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0500.permutations pair_query0500.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0500 pair0500 500 500 28 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0500 pair_query0500 holo_map028 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 59 59 0 0 7 59 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 7 59 28 3 4 4 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0528 ordered_query0528 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 7 59 7 28 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3960 ordered_query3960 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 7 7 0 0 59 7 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4012 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3960 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0500_0621 :
    rowColumnCheck integerGrams directData pair0500 621 = true :=
  row_decoded_column integerGrams directData pair0500 pair0621 621 pair_query0621.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair0621 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0500 pair0621 7 59 9 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0500.permutations
    pair_query0621.permutations (row_hnum_of_cached_queries integerGrams directData pair0500 pair0621 500 621 28 3 4 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0500
    pair_query0621 holo_map028 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 63 59 200 2 27 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    63 9 59 212 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0532 ordered_query0662 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 9 63 7 212 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3962 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    63 9 7 200 2 7 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4016 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0218 (by decide +kernel) )) scalar056_02)

theorem coefficient_0500_0842 :
    rowColumnCheck integerGrams directData pair0500 842 = true :=
  row_decoded_column integerGrams directData pair0500 pair0842 842 pair_query0842.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair0842 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0500
    pair0842 7 59 13 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0500.permutations pair_query0842.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0500 pair0842 500 842 28 3 4 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0500 pair_query0842 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 62 59 204 2 23 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 62 13 59 208 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0531 ordered_query0930 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 13 62 7 208 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3966 ordered_query4161
    mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 13 7 204 2 7 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4015 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) )) scalar056_06)

theorem coefficient_0500_1856 :
    rowColumnCheck integerGrams directData pair0500 1856 = true :=
  row_decoded_column integerGrams directData pair0500 pair1856 1856 pair_query1856.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair1856 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0500
    pair1856 7 59 38 51 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0500.permutations pair_query1856.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0500 pair1856 500 1856 28 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0500 pair_query1856 holo_map028
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 51 59 141 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0507 ordered_query3476 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 38 59 145 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0520 ordered_query2605 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 38 51 7 145 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3991 ordered_query3424 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 51 38 7 141 3 16 9 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4004 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) )) scalar056_05)

theorem coefficient_0500_1934 :
    rowColumnCheck integerGrams directData pair0500 1934 = true :=
  row_decoded_column integerGrams directData pair0500 pair1934 1934 pair_query1934.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0500 pair1934 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0500 pair1934 7 59 41 48 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0500.permutations
    pair_query1934.permutations (row_hnum_of_cached_queries integerGrams directData pair0500 pair1934 500 1934 28 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0500
    pair_query1934 holo_map028 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 48 59 129 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0510 ordered_query3275 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    48 41 59 157 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0517 ordered_query2806 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 41 48 7 157 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3994 ordered_query3223 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    48 41 7 129 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4001 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0739 (by decide +kernel) )) scalar056_02)

theorem coefficient_0501_0061 :
    rowColumnCheck integerGrams directData pair0501 61 = true :=
  row_decoded_column integerGrams directData pair0501 pair0061 61 pair_query0061.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair0061 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0501 pair0061 7 60 0 61 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0501.permutations
    pair_query0061.permutations (row_hnum_of_cached_queries integerGrams directData pair0501 pair0061 501 61 20 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0501
    pair_query0061 holo_map020 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 61 60 132 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    61 0 60 144 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0530 ordered_query0060 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 0 61 7 144 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4020 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 61 0 7 132 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4081 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_0501_0315 :
    rowColumnCheck integerGrams directData pair0501 315 = true :=
  row_decoded_column integerGrams directData pair0501 pair0315 315 pair_query0315.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair0315 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0501 pair0315 7 60 4 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0501.permutations
    pair_query0315.permutations (row_hnum_of_cached_queries integerGrams directData pair0501 pair0315 501 315 20 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0501
    pair_query0315 holo_map020 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 57 60 128 1 11 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0473 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0449 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    57 4 60 148 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0526 ordered_query0328 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 4 57 7 148 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4024
    ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 4 7 128 1 19 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4077 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0761
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0501_0378 :
    rowColumnCheck integerGrams directData pair0501 378 = true :=
  row_decoded_column integerGrams directData pair0501 pair0378 378 pair_query0378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair0378 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0501 pair0378 7 60 5 58 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0501.permutations
    pair_query0378.permutations (row_hnum_of_cached_queries integerGrams directData pair0501 pair0378 501 378 20 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0501
    pair_query0378 holo_map020 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 58 60 136 1 31 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0474 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1269 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 58 5 60 156 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0527 ordered_query0395 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 5 58 7 156 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4025 ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 58 5 7 136 1 39 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4078 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1581 (by decide +kernel) )) scalar063_00)

theorem coefficient_0501_0440 :
    rowColumnCheck integerGrams directData pair0501 440 = true :=
  row_decoded_column integerGrams directData pair0501 pair0440 440 pair_query0440.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair0440 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0501 pair0440 7 60 6 59 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0501.permutations
    pair_query0440.permutations (row_hnum_of_cached_queries integerGrams directData pair0501 pair0440 501 440 20 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0501
    pair_query0440 holo_map020 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 59 60 8 1 31 29 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0475 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    59 6 60 28 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0528 ordered_query0462 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 6 59 7 28 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4026
    ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 6 7 8 1 39 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4079 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1581
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0501_0501 :
    rowColumnCheck integerGrams directData pair0501 501 = true :=
  row_decoded_column integerGrams directData pair0501 pair0501 501 pair_query0501.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair0501 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0501
    pair0501 7 60 7 60 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0501.permutations pair_query0501.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0501 pair0501 501 501 20 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0501 pair_query0501 holo_map020 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 60 60 0 0 7 60 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 7 60 20 2 4 4 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0529 ordered_query0529 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 7 60 7 20 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query4027
    ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 7 7 0 0 60 7 67 1
    1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4080 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4027 (by decide +kernel) )) scalar063_06)

theorem coefficient_0501_0563 :
    rowColumnCheck integerGrams directData pair0501 563 = true :=
  row_decoded_column integerGrams directData pair0501 pair0563 563 pair_query0563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair0563 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0501 pair0563 7 60 8 63 0 0 0 0 0 pair_query0501.permutations pair_query0563.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0501 pair0563 501 563 20 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0501 pair_query0563 holo_map020 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 63
    60 192 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 63 8 60 212 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0532 ordered_query0596 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 8 63 7 212 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4028 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 8 7 192 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4083 ordered_query0543 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_0501_0788 :
    rowColumnCheck integerGrams directData pair0501 788 = true :=
  row_decoded_column integerGrams directData pair0501 pair0788 788 pair_query0788.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair0788 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0501 pair0788 7 60 12 62 0 0 0 0 0 pair_query0501.permutations pair_query0788.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0501 pair0788 501 788 20 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0501 pair_query0788 holo_map020 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 62
    60 196 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 62 12 60 208 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0531 ordered_query0864 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 12 62 7 208 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4032 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 12 7 196 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4082 ordered_query0811 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )) scalar065_10)

theorem coefficient_0501_1194 :
    rowColumnCheck integerGrams directData pair0501 1194 = true :=
  row_decoded_column integerGrams directData pair0501 pair1194 1194 pair_query1194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair1194 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0501 pair1194 7 60 20 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0501.permutations
    pair_query1194.permutations (row_hnum_of_cached_queries integerGrams directData pair0501 pair1194 501 1194 20 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0501
    pair_query1194 holo_map020 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 64 60 130 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0489 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    64 20 60 150 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0533 ordered_query1400 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 20 64 7 150 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4040
    ordered_query4295 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 20 7 130 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4084 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0501_1496 :
    rowColumnCheck integerGrams directData pair0501 1496 = true :=
  row_decoded_column integerGrams directData pair0501 pair1496 1496 pair_query1496.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair1496 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0501 pair1496 7 60 27 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0501.permutations
    pair_query1496.permutations (row_hnum_of_cached_queries integerGrams directData pair0501 pair1496 501 1496 20 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0501
    pair_query1496 holo_map020 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 65 60 162 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0496 ordered_query4415 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    65 27 60 182 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0534 ordered_query1869 mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 27 65 7 182 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4047
    ordered_query4362 mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 65 27 7 162 2 7 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4085 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0501_1749 :
    rowColumnCheck integerGrams directData pair0501 1749 = true :=
  row_decoded_column integerGrams directData pair0501 pair1749 1749 pair_query1749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair1749 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0501 pair1749 7 60 34 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0501.permutations
    pair_query1749.permutations (row_hnum_of_cached_queries integerGrams directData pair0501 pair1749 501 1749 20 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0501
    pair_query1749 holo_map020 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 66 60 160 2 2 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0503 ordered_query4482 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0072 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 66 34 60 180 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0535 ordered_query2338 First066Data.first066_mixed_map180
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 34 66 7 180 4 3 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4054 ordered_query4429 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 66 34 7 160 2 7 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4086 ordered_query2285
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0207 (by decide +kernel) )) scalar063_05)

theorem coefficient_0501_1827 :
    rowColumnCheck integerGrams directData pair0501 1827 = true :=
  row_decoded_column integerGrams directData pair0501 pair1827 1827 pair_query1827.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair1827 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0501 pair1827 7 60 37 51 0 0 0 0 0 pair_query0501.permutations pair_query1827.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0501 pair1827 501 1827 20 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0501 pair_query1827 holo_map020 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    37 51 60 133 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0506 ordered_query3477 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 51 37 60 145 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0520 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 51 7 145 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4057 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 51 37 7 133 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4071 ordered_query2486 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0501_1933 :
    rowColumnCheck integerGrams directData pair0501 1933 = true :=
  row_decoded_column integerGrams directData pair0501 pair1933 1933 pair_query1933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair1933 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0501 pair1933 7 60 41 47 0 0 0 0 0 pair_query0501.permutations pair_query1933.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0501 pair1933 501 1933 20 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0501 pair_query1933 holo_map020 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    41 47 60 129 2 2 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0510 ordered_query3209 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 47 41 60 149 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0516 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 41 47 7 149 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4061 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 47 41 7 129 2 25 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4067 ordered_query2754 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0501_1964 :
    rowColumnCheck integerGrams directData pair0501 1964 = true :=
  row_decoded_column integerGrams directData pair0501 pair1964 1964 pair_query1964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair1964 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0501 pair1964 7 60 42 53 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0501.permutations
    pair_query1964.permutations (row_hnum_of_cached_queries integerGrams directData pair0501 pair1964 501 1964 20 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0501
    pair_query1964 holo_map020 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 42 53 60 193 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0511 ordered_query3611 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    53 42 60 213 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0522 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 53 7 213 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query4062 ordered_query3558 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60
    53 42 7 193 3 16 12 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4073 ordered_query2821 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0300 (by decide +kernel) )) scalar063_02)

theorem coefficient_0501_1987 :
    rowColumnCheck integerGrams directData pair0501 1987 = true :=
  row_decoded_column integerGrams directData pair0501 pair1987 1987 pair_query1987.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0501 pair1987 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0501
    pair1987 7 60 43 52 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0501.permutations pair_query1987.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0501 pair1987 501 1987 20 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0501 pair_query1987 holo_map020
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 43 52 60 197 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0512 ordered_query3544 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 52 43 60 209 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0521 ordered_query2941 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 43 52 7 209 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4063 ordered_query3491
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 52 43 7 197 3 16 13 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4072 ordered_query2888 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0502_0060 :
    rowColumnCheck integerGrams directData pair0502 60 = true :=
  row_decoded_column integerGrams directData pair0502 pair0060 60 pair_query0060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair0060 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0502 pair0060 7 61 0 60 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0502.permutations
    pair_query0060.permutations (row_hnum_of_cached_queries integerGrams directData pair0502 pair0060 502 60 144 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0502
    pair_query0060 holo_map144 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 60 61 132 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    60 0 61 20 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0529 ordered_query0061 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 0 60 7 20 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4087 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 60 0 7 132 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4147 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_0502_0125 :
    rowColumnCheck integerGrams directData pair0502 125 = true :=
  row_decoded_column integerGrams directData pair0502 pair0125 125 pair_query0125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair0125 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0502 pair0125 7 61 1 59 0 0 0 0 0 pair_query0502.permutations pair_query0125.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0502 pair0125 502 125 144 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0502 pair_query0125 holo_map144 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1
    59 61 140 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 59 1 61 28 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0528 ordered_query0128 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 1 59 7 28 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4088 ordered_query3960 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 1 7 140 2 16 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4146 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_0502_0189 :
    rowColumnCheck integerGrams directData pair0502 189 = true :=
  row_decoded_column integerGrams directData pair0502 pair0189 189 pair_query0189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair0189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0502 pair0189 7 61 2 58 0 0 0 0 0 pair_query0502.permutations pair_query0189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0502 pair0189 502 189 144 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0502 pair_query0189 holo_map144 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    58 61 12 2 19 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 58 2 61 156 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0527 ordered_query0195 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0072
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 2 58 7 156 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4089 ordered_query3893 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 58 2 7 12 2 16 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4145 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_0502_0252 :
    rowColumnCheck integerGrams directData pair0502 252 = true :=
  row_decoded_column integerGrams directData pair0502 pair0252 252 pair_query0252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair0252 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0502 pair0252 7 61 3 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0502.permutations
    pair_query0252.permutations (row_hnum_of_cached_queries integerGrams directData pair0502 pair0252 502 252 144 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0502
    pair_query0252 holo_map144 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 57 61 4 1 13 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0472 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    57 3 61 148 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0526 ordered_query0262 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 3 57 7 148 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4090
    ordered_query3826 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 3 7 4 1 19 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4144 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0763
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0502_0502 :
    rowColumnCheck integerGrams directData pair0502 502 = true :=
  row_decoded_column integerGrams directData pair0502 pair0502 502 pair_query0502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair0502 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0502
    pair0502 7 61 7 61 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0502.permutations pair_query0502.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0502 pair0502 502 502 144 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0502 pair_query0502 holo_map144
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 61 61 0 0 7 61 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 7
    61 144 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0530 ordered_query0530 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 7 61 7 144 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query4094 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 7 7 0 0 61 7 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4148 ordered_query0476 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4094 (by decide +kernel) )) scalar063_06)

theorem coefficient_0502_0733 :
    rowColumnCheck integerGrams directData pair0502 733 = true :=
  row_decoded_column integerGrams directData pair0502 pair0733 733 pair_query0733.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair0733 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0502 pair0733 7 61 11 62 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0502.permutations
    pair_query0733.permutations (row_hnum_of_cached_queries integerGrams directData pair0502 pair0733 502 733 144 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0502
    pair_query0733 holo_map144 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 62 61 64 1 33 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0480 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 62 11 61 208 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0531 ordered_query0798 mixed_map208
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 11 62 7 208 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4098 ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 62 11 7 64 1 39 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4149 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1583 (by decide +kernel) )) scalar063_00)

theorem coefficient_0502_0948 :
    rowColumnCheck integerGrams directData pair0502 948 = true :=
  row_decoded_column integerGrams directData pair0502 pair0948 948 pair_query0948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair0948 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0502 pair0948 7 61 15 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0502.permutations
    pair_query0948.permutations (row_hnum_of_cached_queries integerGrams directData pair0502 pair0948 502 948 144 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0502
    pair_query0948 holo_map144 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 63 61 68 1 23 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0484 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0959 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 63 15 61 212 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0532 ordered_query1066 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 15 63 7 212 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4102 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 63 15 7 68 1 29 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4150 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1193 (by decide +kernel) )) scalar063_00)

theorem coefficient_0502_1147 :
    rowColumnCheck integerGrams directData pair0502 1147 = true :=
  row_decoded_column integerGrams directData pair0502 pair1147 1147 pair_query1147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair1147 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0502 pair1147 7 61 19 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0502.permutations
    pair_query1147.permutations (row_hnum_of_cached_queries integerGrams directData pair0502 pair1147 502 1147 144 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0502
    pair_query1147 holo_map144 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 64 61 6 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0488 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    64 19 61 150 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0533 ordered_query1334 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 19 64 7 150 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4106
    ordered_query4295 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 64 19 7 6 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4151 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0502_1456 :
    rowColumnCheck integerGrams directData pair0502 1456 = true :=
  row_decoded_column integerGrams directData pair0502 pair1456 1456 pair_query1456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair1456 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0502 pair1456 7 61 26 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0502.permutations
    pair_query1456.permutations (row_hnum_of_cached_queries integerGrams directData pair0502 pair1456 502 1456 144 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0502
    pair_query1456 holo_map144 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 65 61 38 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0495 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    65 26 61 182 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0534 ordered_query1803 mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 26 65 7 182 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4113
    ordered_query4362 mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 65 26 7 38 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4152 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0502_1716 :
    rowColumnCheck integerGrams directData pair0502 1716 = true :=
  row_decoded_column integerGrams directData pair0502 pair1716 1716 pair_query1716.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair1716 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0502 pair1716 7 61 33 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0502.permutations
    pair_query1716.permutations (row_hnum_of_cached_queries integerGrams directData pair0502 pair1716 502 1716 144 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0502
    pair_query1716 holo_map144 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 66 61 36 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0502 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 66 33 61 180 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0535 ordered_query2272 First066Data.first066_mixed_map180
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 33 66 7 180 4 4 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4120 ordered_query4429 First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 61 66 33 7 36 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4153 ordered_query2218
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0502_1826 :
    rowColumnCheck integerGrams directData pair0502 1826 = true :=
  row_decoded_column integerGrams directData pair0502 pair1826 1826 pair_query1826.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair1826 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0502 pair1826 7 61 37 50 0 0 0 0 0 pair_query0502.permutations pair_query1826.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0502 pair1826 502 1826 144 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0502 pair_query1826 holo_map144 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    37 50 61 133 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0506 ordered_query3411 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 50 37 61 21 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0519 ordered_query2540 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 37 50 7 21 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4124 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 50 37 7 133 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4137 ordered_query2486 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0502_1854 :
    rowColumnCheck integerGrams directData pair0502 1854 = true :=
  row_decoded_column integerGrams directData pair0502 pair1854 1854 pair_query1854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair1854 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0502 pair1854 7 61 38 49 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0502.permutations
    pair_query1854.permutations (row_hnum_of_cached_queries integerGrams directData pair0502 pair1854 502 1854 144 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0502
    pair_query1854 holo_map144 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 38 49 61 141 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0507 ordered_query3344 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    49 38 61 29 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0518 ordered_query2607 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 38 49 7 29 3 17 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4125
    ordered_query3290 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 49 38 7 141 3 17 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4136 ordered_query2553 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0502_1881 :
    rowColumnCheck integerGrams directData pair0502 1881 = true :=
  row_decoded_column integerGrams directData pair0502 pair1881 1881 pair_query1881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair1881 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0502
    pair1881 7 61 39 48 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0502.permutations pair_query1881.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0502 pair1881 502 1881 144 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0502 pair_query1881 holo_map144
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 39 48 61 13 3 4 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0508 ordered_query3277 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 48 39 61 157 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0517 ordered_query2674 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 39 48 7 157 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4126 ordered_query3223
    mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 48 39 7 13 3 17 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4135 ordered_query2620 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )) scalar063_01)

theorem coefficient_0502_1907 :
    rowColumnCheck integerGrams directData pair0502 1907 = true :=
  row_decoded_column integerGrams directData pair0502 pair1907 1907 pair_query1907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0502 pair1907 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0502 pair1907 7 61 40 47 0 0 0 0 0 pair_query0502.permutations pair_query1907.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0502 pair1907 502 1907 144 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0502 pair_query1907 holo_map144 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    40 47 61 5 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0509 ordered_query3210 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 47 40 61 149 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0516 ordered_query2741 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 47 7 149 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4127 ordered_query3156 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 47 40 7 5 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4134 ordered_query2687 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0503_0258 :
    rowColumnCheck integerGrams directData pair0503 258 = true :=
  row_decoded_column integerGrams directData pair0503 pair0258 258 pair_query0258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair0258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0503 pair0258 7 62 3 63 0 0 0 0 0 pair_query0503.permutations pair_query0258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0503 pair0258 503 258 208 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0503 pair_query0258 holo_map208 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    63 62 4 1 13 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0559 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 63 3 62 212 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0532 ordered_query0263 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 3 63 7 212 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4157 ordered_query4228 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 3 7 4 1 29 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1163 (by decide +kernel) )) scalar065_10)

theorem coefficient_0503_0503 :
    rowColumnCheck integerGrams directData pair0503 503 = true :=
  row_decoded_column integerGrams directData pair0503 pair0503 503 pair_query0503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair0503 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0503
    pair0503 7 62 7 62 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0503.permutations pair_query0503.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0503 pair0503 503 503 208 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0503 pair_query0503 holo_map208
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 62 62 0 0 7 62 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 62 7
    62 208 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0531 ordered_query0531 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 7 62 7 208 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4161
    ordered_query4161 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 62 7 7 0 0 62 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4216 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4161 (by decide +kernel) )) scalar056_13)

theorem coefficient_0503_0732 :
    rowColumnCheck integerGrams directData pair0503 732 = true :=
  row_decoded_column integerGrams directData pair0503 pair0732 732 pair_query0732.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair0732 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0503
    pair0732 7 62 11 61 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0503.permutations pair_query0732.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0503 pair0732 503 732 208 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0503 pair_query0732
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 61 62 64 1 33 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0480 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    61 11 62 144 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0530 ordered_query0799 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 11 61 7 144 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4165 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 62 61 11 7 64 1 29 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4215 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1183 (by decide +kernel) )) scalar036_01)

theorem coefficient_0503_0786 :
    rowColumnCheck integerGrams directData pair0503 786 = true :=
  row_decoded_column integerGrams directData pair0503 pair0786 786 pair_query0786.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair0786 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0503 pair0786 7 62 12 60 0 0 0 0 0 pair_query0503.permutations pair_query0786.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0503 pair0786 503 786 208 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0503 pair_query0786 holo_map208 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12
    60 62 196 2 21 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 60 12 62 20 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0529 ordered_query0866 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 12 60 7 20 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4166 ordered_query4027
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 12 7 196 2 16 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4214 ordered_query0811 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) )) scalar065_10)

theorem coefficient_0503_0839 :
    rowColumnCheck integerGrams directData pair0503 839 = true :=
  row_decoded_column integerGrams directData pair0503 pair0839 839 pair_query0839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0503 pair0839 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0503
    pair0839 7 62 13 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0503.permutations pair_query0839.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0503 pair0839 503 839 208 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0503 pair_query0839
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 59 62 204 2 23 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 59 13 62 28 3 4 6 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0528 ordered_query0933 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 59 7 28 3 12 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4167 ordered_query3960 mixed_map028
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 13 7 204 2 16 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4213 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0474 (by decide +kernel) )) scalar056_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
