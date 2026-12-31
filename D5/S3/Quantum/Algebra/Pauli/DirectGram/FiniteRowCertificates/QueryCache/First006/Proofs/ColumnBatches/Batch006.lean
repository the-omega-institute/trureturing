/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch006.coefficient_0417_1201
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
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

theorem coefficient_0417_1201 :
    rowColumnCheck integerGrams directData pair0417 1201 = true :=
  row_decoded_column integerGrams directData pair0417 pair1201 1201 pair_query1201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair1201 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0417
    pair1201 6 36 21 25 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0417.permutations pair_query1201.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0417 pair1201 417 1201 236 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0417 pair_query1201
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 21 25 36 202 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0423 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    25 21 36 38 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0427 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 25 6 38 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2433
    ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 21 6 202 3 17 12 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2437 ordered_query1413 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0418_0172 :
    rowColumnCheck integerGrams directData pair0418 172 = true :=
  row_decoded_column integerGrams directData pair0418 pair0172 172 pair_query0172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0172 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0418
    pair0172 6 37 2 41 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0418.permutations pair_query0172.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0418 pair0172 418 172 141 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0172 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 41 37 4 1 12 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0404 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 2 37 137 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0443 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 2 41 6 137 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2481 ordered_query2753 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 2 6 4 1 7 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2520 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0282 (by decide +kernel) )) scalar036_02)

theorem coefficient_0418_0297 :
    rowColumnCheck integerGrams directData pair0418 297 = true :=
  row_decoded_column integerGrams directData pair0418 pair0297 297 pair_query0297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0297 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0418
    pair0297 6 37 4 39 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0418.permutations pair_query0297.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0418 pair0297 418 297 141 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0297 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 39 37 136 1 11 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0406 ordered_query2650 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 4 37 5 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0441 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 37 4 39 6 5 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2483 ordered_query2619 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 39 4 6 136 1 7 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2518 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0281 (by decide +kernel) )) scalar036_02)

theorem coefficient_0418_0360 :
    rowColumnCheck integerGrams directData pair0418 360 = true :=
  row_decoded_column integerGrams directData pair0418 pair0360 360 pair_query0360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0360 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0418 pair0360 6 37 5 40 0 0 0 0 0 pair_query0418.permutations pair_query0360.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0418 pair0360 418 360 141 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0360 holo_map141 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5
    40 37 128 1 21 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query2717 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0857 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 40 5 37 13 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0442 ordered_query0372 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 5 40 6 13 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2484 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 40 5 6 128 1 7 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2519 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0311 (by decide +kernel) )) scalar065_10)

theorem coefficient_0418_0418 :
    rowColumnCheck integerGrams directData pair0418 418 = true :=
  row_decoded_column integerGrams directData pair0418 pair0418 418 pair_query0418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0418 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0418 pair0418 6 37 6 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0418.permutations
    pair_query0418.permutations (row_hnum_of_cached_queries integerGrams directData pair0418 pair0418 418 418 141 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0418
    pair_query0418 holo_map141 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 37 37 0 0 6 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0408 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0439 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 37 6 37 141 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0439 ordered_query0439 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 6 37 6 141 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2485 ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 6 6 0 0 37 6 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2485 (by decide +kernel) )) scalar036_03)

theorem coefficient_0418_0479 :
    rowColumnCheck integerGrams directData pair0418 479 = true :=
  row_decoded_column integerGrams directData pair0418 pair0479 479 pair_query0479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0479 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0418 pair0479 6 37 7 38 0 0 0 0 0 pair_query0418.permutations pair_query0479.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0418 pair0479 418 479 141 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0479 holo_map141 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    38 37 8 1 21 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query2583 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0857 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 38 7 37 133 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0440 ordered_query0506 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0056
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 7 38 6 133 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2486 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 38 7 6 8 1 7 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2517 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0311 (by decide +kernel) )) scalar065_10)

theorem coefficient_0418_0658 :
    rowColumnCheck integerGrams directData pair0418 658 = true :=
  row_decoded_column integerGrams directData pair0418 pair0658 658 pair_query0658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0658 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0418 pair0658 6 37 10 43 0 0 0 0 0 pair_query0418.permutations pair_query0658.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0418 pair0658 418 658 141 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0658 holo_map141 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 43
    37 64 1 32 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0412 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1297 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 43 10 37 205 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0445 ordered_query0707 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 10 43 6 205 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2489 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 10 6 64 1 7 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0302 (by decide +kernel) )) scalar065_10)

theorem coefficient_0418_0875 :
    rowColumnCheck integerGrams directData pair0418 875 = true :=
  row_decoded_column integerGrams directData pair0418 pair0875 875 pair_query0875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0875 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0418 pair0875 6 37 14 42 0 0 0 0 0 pair_query0418.permutations pair_query0875.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0418 pair0875 418 875 141 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0875 holo_map141 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 42
    37 68 1 22 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0897 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 42 14 37 201 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0444 ordered_query0975 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 14 42 6 201 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2493 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 14 6 68 1 7 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0312 (by decide +kernel) )) scalar065_10)

theorem coefficient_0418_2119 :
    rowColumnCheck integerGrams directData pair0418 2119 = true :=
  row_decoded_column integerGrams directData pair0418 pair2119 2119 pair_query2119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair2119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0418 pair2119 6 37 49 61 0 0 0 0 0 pair_query0418.permutations pair_query2119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0418 pair2119 418 2119 141 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0418 pair_query2119 holo_map141 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49
    61 37 21 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0451 ordered_query4124 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 61 49 37 152 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0463 ordered_query3320 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 49 61 6 152 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2528 ordered_query4093
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 61 49 6 21 2 20 12 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2540 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )) scalar065_10)

theorem coefficient_0418_2150 :
    rowColumnCheck integerGrams directData pair0418 2150 = true :=
  row_decoded_column integerGrams directData pair0418 pair2150 2150 pair_query2150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair2150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0418 pair2150 6 37 51 59 0 0 0 0 0 pair_query0418.permutations pair_query2150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0418 pair2150 418 2150 141 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0418 pair_query2150 holo_map141 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51
    59 37 153 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0453 ordered_query3990 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 59 51 37 20 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0461 ordered_query3454 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 51 59 6 20 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2530 ordered_query3959
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 59 51 6 153 2 20 11 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2538 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0419_0236 :
    rowColumnCheck integerGrams directData pair0419 236 = true :=
  row_decoded_column integerGrams directData pair0419 pair0236 236 pair_query0236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0236 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0419 pair0236 6 38 3 41 0 0 0 0 0 pair_query0419.permutations pair_query0236.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0419 pair0236 419 236 133 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0236 holo_map133 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    41 38 12 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query2785 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 41 3 38 137 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0443 ordered_query0239 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 3 41 6 137 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2549 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 41 3 6 12 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2587 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_0419_0298 :
    rowColumnCheck integerGrams directData pair0419 298 = true :=
  row_decoded_column integerGrams directData pair0419 pair0298 298 pair_query0298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0419 pair0298 6 38 4 40 0 0 0 0 0 pair_query0419.permutations pair_query0298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0419 pair0298 419 298 133 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0298 holo_map133 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4
    40 38 136 1 11 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query2718 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 40 4 38 13 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0442 ordered_query0306 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 4 40 6 13 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2550 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 40 4 6 136 1 27 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2586 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1081 (by decide +kernel) )) scalar065_10)

theorem coefficient_0419_0359 :
    rowColumnCheck integerGrams directData pair0419 359 = true :=
  row_decoded_column integerGrams directData pair0419 pair0359 359 pair_query0359.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0359 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0419
    pair0359 6 38 5 39 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0419.permutations pair_query0359.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0419 pair0359 419 359 133 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0359
    holo_map133 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 39 38 128 1 21 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0407 ordered_query2651 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0867 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    39 5 38 5 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0441 ordered_query0373 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 5 39 6 5 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2551
    ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 39 5 6 128 1 37 31 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2585 ordered_query0341 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1511
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0419_0419 :
    rowColumnCheck integerGrams directData pair0419 419 = true :=
  row_decoded_column integerGrams directData pair0419 pair0419 419 pair_query0419.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0419 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0419
    pair0419 6 38 6 38 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0419.permutations pair_query0419.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0419 pair0419 419 419 133 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0419 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 38 38 0 0 6 38 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0440 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 38 6
    38 133 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0440 ordered_query0440 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 6 38 6 133 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2552
    ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 6 6 0 0 38 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2584 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2552 (by decide +kernel) )) scalar056_13)

theorem coefficient_0419_0478 :
    rowColumnCheck integerGrams directData pair0419 478 = true :=
  row_decoded_column integerGrams directData pair0419 pair0478 478 pair_query0478.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0478 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0419 pair0478 6 38 7 37 0 0 0 0 0 pair_query0419.permutations pair_query0478.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0419 pair0478 419 478 133 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0478 holo_map133 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7
    37 38 8 1 21 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0409 ordered_query2517 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0847 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 37 7 38 141 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0439 ordered_query0507 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0040
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 7 37 6 141 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2553 ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 37 7 6 8 1 17 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2583 ordered_query0475 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0419_0714 :
    rowColumnCheck integerGrams directData pair0419 714 = true :=
  row_decoded_column integerGrams directData pair0419 pair0714 714 pair_query0714.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0714 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0419 pair0714 6 38 11 43 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0419.permutations
    pair_query0714.permutations (row_hnum_of_cached_queries integerGrams directData pair0419 pair0714 419 714 133 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0419
    pair_query0714 holo_map133 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 11 43 38 72 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0413 ordered_query2919 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    43 11 38 205 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0445 ordered_query0775 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 11 43 6 205 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2557 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38
    43 11 6 72 2 5 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2589 ordered_query0743 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0163 (by decide +kernel) )) scalar056_02)

theorem coefficient_0419_0927 :
    rowColumnCheck integerGrams directData pair0419 927 = true :=
  row_decoded_column integerGrams directData pair0419 pair0927 927 pair_query0927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0927 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0419
    pair0927 6 38 15 42 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0419.permutations pair_query0927.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0419 pair0927 419 927 133 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0927 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 42 38 76 2 22 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0417 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 42 15 38 201 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0444 ordered_query1043 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 15 42 6 201 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2561 ordered_query2820
    mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 15 6 76 2 5 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2588 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) )) scalar056_06)

theorem coefficient_0419_2136 :
    rowColumnCheck integerGrams directData pair0419 2136 = true :=
  row_decoded_column integerGrams directData pair0419 pair2136 2136 pair_query2136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair2136 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0419
    pair2136 6 38 50 61 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0419.permutations pair_query2136.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0419 pair2136 419 2136 133 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0419 pair_query2136 holo_map133
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 50 61 38 29 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0452 ordered_query4125 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 61 50 38 152 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0463 ordered_query3388 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 50 61 6 152 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2596
    ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 61 50 6 29 3 14 10 18
    (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2607 ordered_query3356 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0419_2151 :
    rowColumnCheck integerGrams directData pair0419 2151 = true :=
  row_decoded_column integerGrams directData pair0419 pair2151 2151 pair_query2151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair2151 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0419 pair2151 6 38 51 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0419.permutations
    pair_query2151.permutations (row_hnum_of_cached_queries integerGrams directData pair0419 pair2151 419 2151 133 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0419
    pair_query2151 holo_map133 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 60 38 153 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0453 ordered_query4058 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    60 51 38 28 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0462 ordered_query3455 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 51 60 6 28 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2597
    ordered_query4026 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 60 51 6 153 2 22 11 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2606 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0420_0041 :
    rowColumnCheck integerGrams directData pair0420 41 = true :=
  row_decoded_column integerGrams directData pair0420 pair0041 41 pair_query0041.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0041 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0420 pair0041 6 39 0 41 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0420.permutations
    pair_query0041.permutations (row_hnum_of_cached_queries integerGrams directData pair0420 pair0041 420 41 5 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0420
    pair_query0041 holo_map005 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 41 39 140 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query2786 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    41 0 39 137 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0443 ordered_query0039 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 0 41 6 137 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2613
    ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 41 0 6 140 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2654 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0420_0295 :
    rowColumnCheck integerGrams directData pair0420 295 = true :=
  row_decoded_column integerGrams directData pair0420 pair0295 295 pair_query0295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0295 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0420 pair0295 6 39 4 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0420.permutations
    pair_query0295.permutations (row_hnum_of_cached_queries integerGrams directData pair0420 pair0295 420 295 5 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0420
    pair_query0295 holo_map005 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 37 39 136 1 11 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0406 ordered_query2518 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0447 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    37 4 39 141 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0439 ordered_query0307 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 4 37 6 141 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2617
    ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 37 4 6 136 1 17 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2650 ordered_query0274 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0681
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0420_0358 :
    rowColumnCheck integerGrams directData pair0420 358 = true :=
  row_decoded_column integerGrams directData pair0420 pair0358 358 pair_query0358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0358 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0420 pair0358 6 39 5 38 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0420.permutations
    pair_query0358.permutations (row_hnum_of_cached_queries integerGrams directData pair0420 pair0358 420 358 5 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0420
    pair_query0358 holo_map005 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 38 39 128 1 21 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0407 ordered_query2585 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0877 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 38 5 39 133 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0440 ordered_query0374 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 5 38 6 133 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2618 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 39 38 5 6 128 1 27 31 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2651 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1111 (by decide +kernel) )) scalar063_00)

theorem coefficient_0420_0420 :
    rowColumnCheck integerGrams directData pair0420 420 = true :=
  row_decoded_column integerGrams directData pair0420 pair0420 420 pair_query0420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0420 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0420
    pair0420 6 39 6 39 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0420.permutations pair_query0420.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0420 pair0420 420 420 5 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0420 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 39 39 0 0 6 39 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0441 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 6 39 5 2 3 3 28 1 1
    17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0441 ordered_query0441 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 6 39 6 5 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2619 ordered_query2619 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 6 6 0 0 39 6 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2652 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2619 (by decide +kernel) ))
    scalar063_06)

theorem coefficient_0420_0481 :
    rowColumnCheck integerGrams directData pair0420 481 = true :=
  row_decoded_column integerGrams directData pair0420 pair0481 481 pair_query0481.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0481 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0420 pair0481 6 39 7 40 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0420.permutations
    pair_query0481.permutations (row_hnum_of_cached_queries integerGrams directData pair0420 pair0481 420 481 5 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0420
    pair_query0481 holo_map005 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 40 39 8 1 21 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0409 ordered_query2719 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0877 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    40 7 39 13 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0442 ordered_query0508 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 7 40 6 13 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2620
    ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 40 7 6 8 1 27 31 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2653 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1111
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0420_0543 :
    rowColumnCheck integerGrams directData pair0420 543 = true :=
  row_decoded_column integerGrams directData pair0420 pair0543 543 pair_query0543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0543 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0420 pair0543 6 39 8 43 0 0 0 0 0 pair_query0420.permutations pair_query0543.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0420 pair0543 420 543 5 2 3 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0543 holo_map005 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 8 43
    39 200 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0410 ordered_query2920 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 43 8 39 205 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0445 ordered_query0575 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 8 43 6 205 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2621 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 43 8 6 200 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2656 ordered_query0542 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0420_0768 :
    rowColumnCheck integerGrams directData pair0420 768 = true :=
  row_decoded_column integerGrams directData pair0420 pair0768 768 pair_query0768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0768 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0420 pair0768 6 39 12 42 0 0 0 0 0 pair_query0420.permutations pair_query0768.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0420 pair0768 420 768 5 2 3 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0768 holo_map005 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12 42
    39 204 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 42 12 39 201 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0444 ordered_query0843 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 12 42 6 201 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2625 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 12 6 204 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2655 ordered_query0810 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_0420_1174 :
    rowColumnCheck integerGrams directData pair0420 1174 = true :=
  row_decoded_column integerGrams directData pair0420 pair1174 1174 pair_query1174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair1174 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0420 pair1174 6 39 20 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0420.permutations
    pair_query1174.permutations (row_hnum_of_cached_queries integerGrams directData pair0420 pair1174 420 1174 5 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0420
    pair_query1174 holo_map005 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 20 44 39 138 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0422 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    44 20 39 143 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0446 ordered_query1379 mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 20 44 6 143 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2633
    ordered_query2954 mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 20 6 138 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2657 ordered_query1346 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0420_1476 :
    rowColumnCheck integerGrams directData pair0420 1476 = true :=
  row_decoded_column integerGrams directData pair0420 pair1476 1476 pair_query1476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair1476 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0420 pair1476 6 39 27 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0420.permutations
    pair_query1476.permutations (row_hnum_of_cached_queries integerGrams directData pair0420 pair1476 420 1476 5 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0420
    pair_query1476 holo_map005 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 27 45 39 170 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0429 ordered_query3054 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    45 27 39 175 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0447 ordered_query1848 mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 27 45 6 175 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2640
    ordered_query3021 mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 45 27 6 170 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2658 ordered_query1815 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0420_1729 :
    rowColumnCheck integerGrams directData pair0420 1729 = true :=
  row_decoded_column integerGrams directData pair0420 pair1729 1729 pair_query1729.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair1729 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0420 pair1729 6 39 34 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0420.permutations
    pair_query1729.permutations (row_hnum_of_cached_queries integerGrams directData pair0420 pair1729 420 1729 5 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0420
    pair_query1729 holo_map005 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 34 46 39 168 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0436 ordered_query3121 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 46 34 39 173 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0448 ordered_query2317 mixed_map173 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 34 46 6 173 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2647 ordered_query3088 mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39
    46 34 6 168 2 5 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2659 ordered_query2284 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0151 (by decide +kernel) )) scalar063_05)

theorem coefficient_0420_2082 :
    rowColumnCheck integerGrams directData pair0420 2082 = true :=
  row_decoded_column integerGrams directData pair0420 pair2082 2082 pair_query2082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair2082 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0420 pair2082 6 39 47 61 0 0 0 0 0 pair_query0420.permutations pair_query2082.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0420 pair2082 420 2082 5 2 3 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0420 pair_query2082 holo_map005 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 47
    61 39 157 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0449 ordered_query4126 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 61 47 39 152 2 2 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0463 ordered_query3188 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 47 61 6 152 2 25 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2660 ordered_query4093
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0711 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 61 47 6 157 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2674 ordered_query3155 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0420_2148 :
    rowColumnCheck integerGrams directData pair0420 2148 = true :=
  row_decoded_column integerGrams directData pair0420 pair2148 2148 pair_query2148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair2148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0420 pair2148 6 39 51 57 0 0 0 0 0 pair_query0420.permutations pair_query2148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0420 pair2148 420 2148 5 2 3 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0420 pair_query2148 holo_map005 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51
    57 39 153 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0453 ordered_query3858 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 57 51 39 156 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query3456 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 51 57 6 156 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2664 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 57 51 6 153 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2670 ordered_query3423
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0420_2169 :
    rowColumnCheck integerGrams directData pair0420 2169 = true :=
  row_decoded_column integerGrams directData pair0420 pair2169 2169 pair_query2169.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair2169 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0420 pair2169 6 39 52 63 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0420.permutations
    pair_query2169.permutations (row_hnum_of_cached_queries integerGrams directData pair0420 pair2169 420 2169 5 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0420
    pair_query2169 holo_map005 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 52 63 39 217 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0454 ordered_query4260 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 63 52 39 220 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0465 ordered_query3523 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 52 63 6 220 3 16 13 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2665 ordered_query4227 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 39 63 52 6 217 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2676 ordered_query3490 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_0420_2182 :
    rowColumnCheck integerGrams directData pair0420 2182 = true :=
  row_decoded_column integerGrams directData pair0420 pair2182 2182 pair_query2182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair2182 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0420
    pair2182 6 39 53 62 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0420.permutations pair_query2182.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0420 pair2182 420 2182 5 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0420 pair_query2182 holo_map005 holo_dim2
    holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 53 62 39 221 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0455 ordered_query4193 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 62 53 39 216 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0464 ordered_query3590 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 53 62 6 216 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2666 ordered_query4160
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 62 53 6 221 3 14 13 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2675 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0421_0107 :
    rowColumnCheck integerGrams directData pair0421 107 = true :=
  row_decoded_column integerGrams directData pair0421 pair0107 107 pair_query0107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0107 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0421 pair0107 6 40 1 41 0 0 0 0 0 pair_query0421.permutations pair_query0107.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0421 pair0107 421 107 13 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0107 holo_map013 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1 41
    40 132 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 41 1 40 137 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0443 ordered_query0107 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 1 41 6 137 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2681 ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 1 6 132 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0073 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_0421_0296 :
    rowColumnCheck integerGrams directData pair0421 296 = true :=
  row_decoded_column integerGrams directData pair0421 pair0296 296 pair_query0296.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0296 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0421 pair0296 6 40 4 38 0 0 0 0 0 pair_query0421.permutations pair_query0296.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0421 pair0296 421 296 13 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0296 holo_map013 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 4 38
    40 136 1 11 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0406 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0467 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 38 4 40 133 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0440 ordered_query0308 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 4 38 6 133 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2684 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 4 6 136 1 37 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2718 ordered_query0274 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1481 (by decide +kernel) )) scalar065_10)

theorem coefficient_0421_0357 :
    rowColumnCheck integerGrams directData pair0421 357 = true :=
  row_decoded_column integerGrams directData pair0421 pair0357 357 pair_query0357.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0357 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0421 pair0357 6 40 5 37 0 0 0 0 0 pair_query0421.permutations pair_query0357.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0421 pair0357 421 357 13 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0357 holo_map013 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 5 37
    40 128 1 21 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0407 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0847 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 37 5 40 141 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0439 ordered_query0375 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 5 37 6 141 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2685 ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 5 6 128 1 17 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2717 ordered_query0341 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0711 (by decide +kernel) )) scalar065_10)

theorem coefficient_0421_0421 :
    rowColumnCheck integerGrams directData pair0421 421 = true :=
  row_decoded_column integerGrams directData pair0421 pair0421 421 pair_query0421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0421 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0421
    pair0421 6 40 6 40 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0421.permutations pair_query0421.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0421 pair0421 421 421 13 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0421 holo_map013 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 40 40 0 0 6 40 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0408
    ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0442 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 40 6 40 13 3 3 3 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0442 ordered_query0442 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 6 40 6 13 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2686 ordered_query2686 mixed_map013
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 6 6 0 0 40 6 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2720 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2686 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0421_0480 :
    rowColumnCheck integerGrams directData pair0421 480 = true :=
  row_decoded_column integerGrams directData pair0421 pair0480 480 pair_query0480.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0480 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0421
    pair0480 6 40 7 39 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0421.permutations pair_query0480.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0421 pair0480 421 480 13 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0480 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 7 39 40 8 1 21 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0409 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0867 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 39 7 40 5 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0441 ordered_query0509 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 7 39 6 5 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2687 ordered_query2619 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 39 7 6 8 1 37 31 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2719 ordered_query0475 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1511 (by decide +kernel) )) scalar036_01)

theorem coefficient_0421_0601 :
    rowColumnCheck integerGrams directData pair0421 601 = true :=
  row_decoded_column integerGrams directData pair0421 pair0601 601 pair_query0601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0601 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0421
    pair0601 6 40 9 43 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0421.permutations pair_query0601.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0421 pair0601 421 601 13 3 3 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0601 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 9 43 40 192 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0411 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 43 9 40 205 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0445 ordered_query0643 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 9 43 6 205 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2689 ordered_query2887
    mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 9 6 192 2 5 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0609 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0163 (by decide +kernel) )) scalar056_06)

theorem coefficient_0421_0822 :
    rowColumnCheck integerGrams directData pair0421 822 = true :=
  row_decoded_column integerGrams directData pair0421 pair0822 822 pair_query0822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0822 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0421 pair0822 6 40 13 42 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0421.permutations
    pair_query0822.permutations (row_hnum_of_cached_queries integerGrams directData pair0421 pair0822 421 822 13 3 3 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0421
    pair_query0822 holo_map013 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 42 40 196 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    42 13 40 201 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0444 ordered_query0911 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 13 42 6 201 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2693 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    42 13 6 196 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2722 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0167 (by decide +kernel) )) scalar056_02)

theorem coefficient_0421_2101 :
    rowColumnCheck integerGrams directData pair0421 2101 = true :=
  row_decoded_column integerGrams directData pair0421 pair2101 2101 pair_query2101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair2101 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0421 pair2101 6 40 48 61 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0421.permutations
    pair_query2101.permutations (row_hnum_of_cached_queries integerGrams directData pair0421 pair2101 421 2101 13 3 3 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0421
    pair_query2101 holo_map013 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 48 61 40 149 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0450 ordered_query4127 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 61 48 40 152 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0463 ordered_query3256
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 48 61 6 152 2 27 11 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2728 ordered_query4093 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 61 48 6 149 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2741 ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_0421_2149 :
    rowColumnCheck integerGrams directData pair0421 2149 = true :=
  row_decoded_column integerGrams directData pair0421 pair2149 2149 pair_query2149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair2149 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0421
    pair2149 6 40 51 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0421.permutations pair_query2149.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0421 pair2149 421 2149 13 3 3 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0421 pair_query2149 holo_map013
    holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 51 58 40 153 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0453 ordered_query3926 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 58 51 40 148 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0460 ordered_query3457 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 51 58 6 148 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2731 ordered_query3892
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 58 51 6 153 2 23 11 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2738 ordered_query3423 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) )) scalar056_06)

theorem coefficient_0422_0039 :
    rowColumnCheck integerGrams directData pair0422 39 = true :=
  row_decoded_column integerGrams directData pair0422 pair0039 39 pair_query0039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0039 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0422 pair0039 6 41 0 39 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0422.permutations
    pair_query0039.permutations (row_hnum_of_cached_queries integerGrams directData pair0422 pair0039 422 39 137 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0422
    pair_query0039 holo_map137 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 0 39 41 140 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0402 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    39 0 41 5 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0441 ordered_query0041 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 0 39 6 5 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2747
    ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 0 6 140 2 14 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2786 ordered_query0006 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0392
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0422_0106 :
    rowColumnCheck integerGrams directData pair0422 106 = true :=
  row_decoded_column integerGrams directData pair0422 pair0106 106 pair_query0106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0422 pair0106 6 41 1 40 0 0 0 0 0 pair_query0422.permutations pair_query0106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0422 pair0106 422 106 137 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0106 holo_map137 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 1
    40 41 132 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0403 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 40 1 41 13 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0442 ordered_query0108 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 1 40 6 13 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2748 ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 1 6 132 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0073 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0422_0168 :
    rowColumnCheck integerGrams directData pair0422 168 = true :=
  row_decoded_column integerGrams directData pair0422 pair0168 168 pair_query0168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0168 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0422 pair0168 6 41 2 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0422.permutations
    pair_query0168.permutations (row_hnum_of_cached_queries integerGrams directData pair0422 pair0168 422 168 137 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0422
    pair_query0168 holo_map137 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2 37 41 4 1 12 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0404 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    37 2 41 141 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0439 ordered_query0175 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 2 37 6 141 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2749
    ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 2 6 4 1 17 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2784 ordered_query0140 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0682
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0422_0233 :
    rowColumnCheck integerGrams directData pair0422 233 = true :=
  row_decoded_column integerGrams directData pair0422 pair0233 233 pair_query0233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0233 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0422 pair0233 6 41 3 38 0 0 0 0 0 pair_query0422.permutations pair_query0233.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0422 pair0233 422 233 137 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0233 holo_map137 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 3
    38 41 12 2 18 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0405 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 38 3 41 133 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0440 ordered_query0242 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0054
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 3 38 6 133 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2750 ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 3 6 12 2 14 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0207 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0422_0422 :
    rowColumnCheck integerGrams directData pair0422 422 = true :=
  row_decoded_column integerGrams directData pair0422 pair0422 422 pair_query0422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0422 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0422
    pair0422 6 41 6 41 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0422.permutations pair_query0422.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0422 pair0422 422 422 137 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0422 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 41 41 0 0 6 41 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0443 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 41 6
    41 137 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0443 ordered_query0443 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 6 41 6 137 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2753
    ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 6 6 0 0 41 6 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2788 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2753 (by decide +kernel) )) scalar063_06)

theorem coefficient_0422_0657 :
    rowColumnCheck integerGrams directData pair0422 657 = true :=
  row_decoded_column integerGrams directData pair0422 pair0657 657 pair_query0657.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0657 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0422 pair0657 6 41 10 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0422.permutations
    pair_query0657.permutations (row_hnum_of_cached_queries integerGrams directData pair0422 pair0657 422 657 137 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0422
    pair_query0657 holo_map137 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 42 41 64 1 32 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0412 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1307 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 42 10 41 201 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0444 ordered_query0711 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 10 42 6 201 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2757 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 42 10 6 64 1 37 22 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2789 ordered_query0676 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1502 (by decide +kernel) )) scalar063_00)

theorem coefficient_0422_0876 :
    rowColumnCheck integerGrams directData pair0422 876 = true :=
  row_decoded_column integerGrams directData pair0422 pair0876 876 pair_query0876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0876 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0422 pair0876 6 41 14 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0422.permutations
    pair_query0876.permutations (row_hnum_of_cached_queries integerGrams directData pair0422 pair0876 422 876 137 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0422
    pair_query0876 holo_map137 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14 43 41 68 1 22 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0416 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0917 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 43 14 41 205 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0445 ordered_query0979 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 14 43 6 205 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2761 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 41 43 14 6 68 1 27 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2790 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1112 (by decide +kernel) )) scalar063_00)

theorem coefficient_0422_1079 :
    rowColumnCheck integerGrams directData pair0422 1079 = true :=
  row_decoded_column integerGrams directData pair0422 pair1079 1079 pair_query1079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair1079 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0422 pair1079 6 41 18 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0422.permutations
    pair_query1079.permutations (row_hnum_of_cached_queries integerGrams directData pair0422 pair1079 422 1079 137 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0422
    pair_query1079 holo_map137 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 18 44 41 6 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0420 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    44 18 41 143 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0446 ordered_query1247 mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 18 44 6 143 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2765
    ordered_query2954 mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 18 6 6 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2791 ordered_query1212 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0422_1395 :
    rowColumnCheck integerGrams directData pair0422 1395 = true :=
  row_decoded_column integerGrams directData pair0422 pair1395 1395 pair_query1395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair1395 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0422 pair1395 6 41 25 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0422.permutations
    pair_query1395.permutations (row_hnum_of_cached_queries integerGrams directData pair0422 pair1395 422 1395 137 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0422
    pair_query1395 holo_map137 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 25 45 41 38 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0427 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    45 25 41 175 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0447 ordered_query1716 mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 25 45 6 175 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2772
    ordered_query3021 mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 25 6 38 2 5 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2792 ordered_query1681 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0152
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0422_1662 :
    rowColumnCheck integerGrams directData pair0422 1662 = true :=
  row_decoded_column integerGrams directData pair0422 pair1662 1662 pair_query1662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair1662 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0422 pair1662 6 41 32 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0422.permutations
    pair_query1662.permutations (row_hnum_of_cached_queries integerGrams directData pair0422 pair1662 422 1662 137 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0422
    pair_query1662 holo_map137 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 32 46 41 36 2 3 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0434 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 46 32 41 173 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0448 ordered_query2185 mixed_map173 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 32 46 6 173 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2779 ordered_query3088 mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    46 32 6 36 2 5 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2793 ordered_query2150 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0152 (by decide +kernel) )) scalar063_05)

theorem coefficient_0422_2080 :
    rowColumnCheck integerGrams directData pair0422 2080 = true :=
  row_decoded_column integerGrams directData pair0422 pair2080 2080 pair_query2080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0422 pair2080 6 41 47 59 0 0 0 0 0 pair_query0422.permutations pair_query2080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0422 pair2080 422 2080 137 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0422 pair_query2080 holo_map137 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 47
    59 41 157 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0449 ordered_query3994 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 59 47 41 20 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0461 ordered_query3190 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 47 59 6 20 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2794 ordered_query3959
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 59 47 6 157 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2806 ordered_query3155 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0422_2100 :
    rowColumnCheck integerGrams directData pair0422 2100 = true :=
  row_decoded_column integerGrams directData pair0422 pair2100 2100 pair_query2100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2100 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0422
    pair2100 6 41 48 60 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0422.permutations pair_query2100.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0422 pair2100 422 2100 137 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0422 pair_query2100 holo_map137
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 48 60 41 149 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0450 ordered_query4061 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 60 48 41 28 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0462 ordered_query3257 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 48 60 6 28 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2795 ordered_query4026
    mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 60 48 6 149 3 15 10 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2807 ordered_query3222 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0422_2115 :
    rowColumnCheck integerGrams directData pair0422 2115 = true :=
  row_decoded_column integerGrams directData pair0422 pair2115 2115 pair_query2115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2115 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0422 pair2115 6 41 49 57 0 0 0 0 0 pair_query0422.permutations pair_query2115.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0422 pair2115 422 2115 137 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0422 pair_query2115 holo_map137 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49
    57 41 21 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0451 ordered_query3860 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 57 49 41 156 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0459 ordered_query3324 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 49 57 6 156 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2796 ordered_query3825 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 57 49 6 21 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2804 ordered_query3289 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0422_2133 :
    rowColumnCheck integerGrams directData pair0422 2133 = true :=
  row_decoded_column integerGrams directData pair0422 pair2133 2133 pair_query2133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2133 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0422 pair2133 6 41 50 58 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0422.permutations
    pair_query2133.permutations (row_hnum_of_cached_queries integerGrams directData pair0422 pair2133 422 2133 137 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0422
    pair_query2133 holo_map137 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 50 58 41 29 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0452 ordered_query3927 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    58 50 41 148 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0460 ordered_query3391 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 50 58 6 148 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2797 ordered_query3892 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    58 50 6 29 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2805 ordered_query3356 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_0423_0174 :
    rowColumnCheck integerGrams directData pair0423 174 = true :=
  row_decoded_column integerGrams directData pair0423 pair0174 174 pair_query0174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0174 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0423 pair0174 6 42 2 43 0 0 0 0 0 pair_query0423.permutations pair_query0174.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0423 pair0174 423 174 201 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0174 holo_map201 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    43 42 4 1 12 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0517 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 43 2 42 205 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0445 ordered_query0176 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 2 43 6 205 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2816 ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 2 6 4 1 27 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2857 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1082 (by decide +kernel) )) scalar065_10)

theorem coefficient_0423_0423 :
    rowColumnCheck integerGrams directData pair0423 423 = true :=
  row_decoded_column integerGrams directData pair0423 pair0423 423 pair_query0423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0423 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0423
    pair0423 6 42 6 42 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0423.permutations pair_query0423.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0423 pair0423 423 423 201 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0423 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 42 42 0 0 6 42 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 42 6
    42 201 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0444 ordered_query0444 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 6 42 6 201 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2820
    ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 6 6 0 0 42 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2856 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2820 (by decide +kernel) )) scalar056_13)

theorem coefficient_0423_0656 :
    rowColumnCheck integerGrams directData pair0423 656 = true :=
  row_decoded_column integerGrams directData pair0423 pair0656 656 pair_query0656.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0656 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0423
    pair0656 6 42 10 41 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0423.permutations pair_query0656.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0423 pair0656 423 656 201 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0656
    holo_map201 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 10 41 42 64 1 32 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0412 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    41 10 42 137 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0443 ordered_query0712 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 10 41 6 137 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2824
    ordered_query2753 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 10 6 64 1 27 22 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2855 ordered_query0676 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1102
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0423_0765 :
    rowColumnCheck integerGrams directData pair0423 765 = true :=
  row_decoded_column integerGrams directData pair0423 pair0765 765 pair_query0765.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0765 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0423 pair0765 6 42 12 39 0 0 0 0 0 pair_query0423.permutations pair_query0765.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0423 pair0765 423 765 201 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0765 holo_map201 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 12
    39 42 204 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0414 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 39 12 42 5 2 3 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0441 ordered_query0846 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 12 39 6 5 2 18 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2826 ordered_query2619 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 12 6 204 2 14 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0810
    mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

theorem coefficient_0423_0820 :
    rowColumnCheck integerGrams directData pair0423 820 = true :=
  row_decoded_column integerGrams directData pair0423 pair0820 820 pair_query0820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0820 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0423 pair0820 6 42 13 40 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0423.permutations
    pair_query0820.permutations (row_hnum_of_cached_queries integerGrams directData pair0423 pair0820 423 820 201 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0423
    pair_query0820 holo_map201 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 13 40 42 196 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0415 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    40 13 42 13 3 3 6 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0442 ordered_query0913 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 13 40 6 13 3 12 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2827
    ordered_query2686 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 13 6 196 2 14 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2854 ordered_query0877 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0423_0870 :
    rowColumnCheck integerGrams directData pair0423 870 = true :=
  row_decoded_column integerGrams directData pair0423 pair0870 870 pair_query0870.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0870 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0423 pair0870 6 42 14 37 0 0 0 0 0 pair_query0423.permutations pair_query0870.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0423 pair0870 423 870 201 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0870 holo_map201 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 14
    37 42 68 1 22 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0416 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0887 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 37 14 42 141 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0439 ordered_query0980 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 14 37 6 141 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2828 ordered_query2485 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 14 6 68 1 17 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2851 ordered_query0944 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0423_0923 :
    rowColumnCheck integerGrams directData pair0423 923 = true :=
  row_decoded_column integerGrams directData pair0423 pair0923 923 pair_query0923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0923 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0423
    pair0923 6 42 15 38 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0423.permutations pair_query0923.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0423 pair0923 423 923 201 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0923
    holo_map201 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 15 38 42 76 2 22 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0417 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6
    38 15 42 133 3 3 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0440 ordered_query1047 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 15 38 6 133 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2829
    ordered_query2552 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 15 6 76 2 14 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2852 ordered_query1011 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0423_2121 :
    rowColumnCheck integerGrams directData pair0423 2121 = true :=
  row_decoded_column integerGrams directData pair0423 pair2121 2121 pair_query2121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair2121 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0423
    pair2121 6 42 49 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0423.permutations pair_query2121.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0423 pair2121 423 2121 201 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0423 pair_query2121 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 49 63 42 21 2 3 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0451 ordered_query4263 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 63 49 42 220 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0465 ordered_query3325 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 49 63 6 220 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2863 ordered_query4227
    mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 63 49 6 21 2 22 12 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2877 ordered_query3289 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0628 (by decide +kernel) )) scalar056_06)

theorem coefficient_0423_2179 :
    rowColumnCheck integerGrams directData pair0423 2179 = true :=
  row_decoded_column integerGrams directData pair0423 pair2179 2179 pair_query2179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair2179 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0423 pair2179 6 42 53 59 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0423.permutations
    pair_query2179.permutations (row_hnum_of_cached_queries integerGrams directData pair0423 pair2179 423 2179 201 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0423
    pair_query2179 holo_map201 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 53 59 42 221 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0455 ordered_query3995 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 6 59 53 42 20 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0461 ordered_query3593
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 53 59 6 20 2 26 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2867 ordered_query3959 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 59 53 6 221 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2873 ordered_query3557 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0424_0173 :
    rowColumnCheck integerGrams directData pair0424 173 = true :=
  row_decoded_column integerGrams directData pair0424 pair0173 173 pair_query0173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0173 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0424 pair0173 6 43 2 42 0 0 0 0 0 pair_query0424.permutations pair_query0173.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0424 pair0173 424 173 205 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0173 holo_map205 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 2
    42 43 4 1 12 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0404 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0507 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 6 42 2 43 201 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0444 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 2 42 6 201 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2883 ordered_query2820 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 2 6 4 1 37 2 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2923 ordered_query0140 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1482 (by decide +kernel) )) scalar065_10)

theorem coefficient_0424_0424 :
    rowColumnCheck integerGrams directData pair0424 424 = true :=
  row_decoded_column integerGrams directData pair0424 pair0424 424 pair_query0424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0424 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0424
    pair0424 6 43 6 43 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0424.permutations pair_query0424.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0424 pair0424 424 424 205 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0424 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 6 43 43 0 0 6 43 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0408 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 6 43 6
    43 205 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0445 ordered_query0445 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 43 6 205 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2887
    ordered_query2887 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 6 6 0 0 43 6 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2924 ordered_query0408 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2887 (by decide +kernel) )) scalar056_13)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
