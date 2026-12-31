/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch004.coefficient_0645_0166
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0645_0166 :
    rowColumnCheck integerGrams directData pair0645 166 = true :=
  row_decoded_column integerGrams directData pair0645 pair0166 166 pair_query0166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair0166 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0645
    pair0166 10 30 2 35 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0645.permutations pair_query0166.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0645 pair0166 645 166 236 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0645 pair_query0166 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 35 30 68 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0672 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35 2 30 168 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0705 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 35 10 168 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2012
    ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 2 10 68 1 6 2 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0242
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0645_0417 :
    rowColumnCheck integerGrams directData pair0645 417 = true :=
  row_decoded_column integerGrams directData pair0645 pair0417 417 pair_query0417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair0417 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0645 pair0417 10 30 6 36 0 0 0 0 0 pair_query0645.permutations pair_query0417.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0645 pair0417 645 417 236 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0645 pair_query0417 holo_map236 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6
    36 30 64 1 22 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 36 6 30 172 3 5 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0706 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 36 10 172 3 7 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 6 10 64 1 6 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) )) scalar065_10)

theorem coefficient_0645_0532 :
    rowColumnCheck integerGrams directData pair0645 532 = true :=
  row_decoded_column integerGrams directData pair0645 pair0532 532 pair_query0532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair0532 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0645
    pair0532 10 30 8 32 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0645.permutations pair_query0532.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0645 pair0532 645 532 236 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0645 pair_query0532 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 32 30 136 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0678 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 8 30 100 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0702 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 32 10 100 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2018
    ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 8 10 136 1 6 2 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0242
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0645_0591 :
    rowColumnCheck integerGrams directData pair0645 591 = true :=
  row_decoded_column integerGrams directData pair0645 pair0591 591 pair_query0591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair0591 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0645 pair0591 10 30 9 33 0 0 0 0 0 pair_query0645.permutations pair_query0591.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0645 pair0591 645 591 236 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0645 pair_query0591 holo_map236 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9
    33 30 128 1 22 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 33 9 30 108 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0703 ordered_query0633 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9 33 10 108 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 9 10 128 1 6 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) )) scalar065_10)

theorem coefficient_0645_0645 :
    rowColumnCheck integerGrams directData pair0645 645 = true :=
  row_decoded_column integerGrams directData pair0645 pair0645 645 pair_query0645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair0645 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0645 pair0645 10 30 10 30 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0645.permutations
    pair_query0645.permutations (row_hnum_of_cached_queries integerGrams directData pair0645 pair0645 645 645 236 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0645
    pair_query0645 holo_map236 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 30 30 0 0 10 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0680 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0700 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 30 10 30 236 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0700 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10 30 10 236 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2020 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 10 10 0 0 30 10 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2040 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2020 (by decide +kernel) )) scalar036_03)

theorem coefficient_0645_0702 :
    rowColumnCheck integerGrams directData pair0645 702 = true :=
  row_decoded_column integerGrams directData pair0645 pair0702 702 pair_query0702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair0702 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0645 pair0702 10 30 11 31 0 0 0 0 0 pair_query0645.permutations pair_query0702.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0645 pair0702 645 702 236 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0645 pair_query0702 holo_map236 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 31 30 8 1 22 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 31 11 30 228 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0701 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11 31 10 228 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2021 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 11 10 8 1 6 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) )) scalar065_10)

theorem coefficient_0645_0867 :
    rowColumnCheck integerGrams directData pair0645 867 = true :=
  row_decoded_column integerGrams directData pair0645 pair0867 867 pair_query0867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair0867 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0645 pair0867 10 30 14 34 0 0 0 0 0 pair_query0645.permutations pair_query0867.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0645 pair0867 645 867 236 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0645 pair_query0867 holo_map236 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 34 30 4 1 22 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0896 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 34 14 30 232 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0704 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14 34 10 232 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 14 10 4 1 6 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0272 (by decide +kernel) )) scalar065_10)

theorem coefficient_0645_1063 :
    rowColumnCheck integerGrams directData pair0645 1063 = true :=
  row_decoded_column integerGrams directData pair0645 pair1063 1063 pair_query1063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair1063 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0645 pair1063 10 30 18 28 0 0 0 0 0 pair_query0645.permutations pair_query1063.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0645 pair1063 645 1063 236 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0645 pair_query1063 holo_map236 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    18 28 30 70 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0688 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 28 18 30 170 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0698 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 28 10 170 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query1886 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 18 10 70 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2038
    ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0645_1201 :
    rowColumnCheck integerGrams directData pair0645 1201 = true :=
  row_decoded_column integerGrams directData pair0645 pair1201 1201 pair_query1201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0645 pair1201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0645 pair1201 10 30 21 25 0 0 0 0 0 pair_query0645.permutations pair_query1201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0645 pair1201 645 1201 236 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0645 pair_query1201 holo_map236 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    21 25 30 138 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0691 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 25 21 30 102 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0695 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21 25 10 102 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query1685 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 25 21 10 138 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2
    ordered_query2035 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0646_0230 :
    rowColumnCheck integerGrams directData pair0646 230 = true :=
  row_decoded_column integerGrams directData pair0646 pair0230 230 pair_query0230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair0230 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0646 pair0230 10 31 3 35 0 0 0 0 0 pair_query0646.permutations pair_query0230.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0646 pair0230 646 230 228 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0646 pair_query0230 holo_map228 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 3
    35 31 76 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 35 3 31 168 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0705 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 35 10 168 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query2355
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 3 10 76 2 4 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2112 ordered_query0211 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0646_0477 :
    rowColumnCheck integerGrams directData pair0646 477 = true :=
  row_decoded_column integerGrams directData pair0646 pair0477 477 pair_query0477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair0477 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0646
    pair0477 10 31 7 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0646.permutations pair_query0477.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0646 pair0477 646 477 228 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0646 pair_query0477
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 36 31 72 2 22 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0677 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    36 7 31 172 3 5 4 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0706 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 36 10 172 3 9 13 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2084
    ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 7 10 72 2 4 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2113 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0646_0533 :
    rowColumnCheck integerGrams directData pair0646 533 = true :=
  row_decoded_column integerGrams directData pair0646 pair0533 533 pair_query0533.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair0533 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0646 pair0533 10 31 8 33 0 0 0 0 0 pair_query0646.permutations pair_query0533.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0646 pair0533 646 533 228 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0646 pair_query0533 holo_map228 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8
    33 31 136 1 12 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 33 8 31 108 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0703 ordered_query0567 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 8 33 10 108 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2085 ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 8 10 136 1 26 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2110 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1042 (by decide +kernel) )) scalar065_10)

theorem coefficient_0646_0590 :
    rowColumnCheck integerGrams directData pair0646 590 = true :=
  row_decoded_column integerGrams directData pair0646 pair0590 590 pair_query0590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair0590 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0646
    pair0590 10 31 9 32 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0646.permutations pair_query0590.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0646 pair0590 646 590 228 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0646 pair_query0590
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 32 31 128 1 22 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0679 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0906 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    32 9 31 100 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0702 ordered_query0634 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 9 32 10 100 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2086 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 32 9 10 128 1 36 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2109 ordered_query0613 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1472 (by decide +kernel) )) scalar036_01)

theorem coefficient_0646_0646 :
    rowColumnCheck integerGrams directData pair0646 646 = true :=
  row_decoded_column integerGrams directData pair0646 pair0646 646 pair_query0646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair0646 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0646
    pair0646 10 31 10 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0646.permutations pair_query0646.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0646 pair0646 646 646 228 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0646 pair_query0646 holo_map228
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 31 31 0 0 10 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0701 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 31
    10 31 228 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0701 ordered_query0701 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 10 31 10 228 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2087
    ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 10 10 0 0 31 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2087 (by decide +kernel) )) scalar056_13)

theorem coefficient_0646_0701 :
    rowColumnCheck integerGrams directData pair0646 701 = true :=
  row_decoded_column integerGrams directData pair0646 pair0701 701 pair_query0701.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair0701 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0646 pair0701 10 31 11 30 0 0 0 0 0 pair_query0646.permutations pair_query0701.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0646 pair0701 646 701 228 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0646 pair_query0701 holo_map228 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    11 30 31 8 1 22 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0681 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0886 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 30 11 31 236 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query0768 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 11 30 10 236 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2088 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 11 10 8 1 16 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query0747 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0646_0919 :
    rowColumnCheck integerGrams directData pair0646 919 = true :=
  row_decoded_column integerGrams directData pair0646 pair0919 919 pair_query0919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair0919 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0646 pair0919 10 31 15 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0646.permutations
    pair_query0919.permutations (row_hnum_of_cached_queries integerGrams directData pair0646 pair0919 646 919 228 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0646
    pair_query0919 holo_map228 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 34 31 12 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    34 15 31 232 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0704 ordered_query1036 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 15 34 10 232 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2092 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    34 15 10 12 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2111 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0139 (by decide +kernel) )) scalar056_02)

theorem coefficient_0646_1111 :
    rowColumnCheck integerGrams directData pair0646 1111 = true :=
  row_decoded_column integerGrams directData pair0646 pair1111 1111 pair_query1111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair1111 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0646
    pair1111 10 31 19 28 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0646.permutations pair_query1111.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0646 pair1111 646 1111 228 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0646 pair_query1111
    holo_map228 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 28 31 78 3 3 15 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0689 ordered_query1907 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    28 19 31 170 2 3 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0698 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 28 10 170 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2096
    ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 28 19 10 78 3 16 10 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2105 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0646_1202 :
    rowColumnCheck integerGrams directData pair0646 1202 = true :=
  row_decoded_column integerGrams directData pair0646 pair1202 1202 pair_query1202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0646 pair1202 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0646 pair1202 10 31 21 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0646.permutations
    pair_query1202.permutations (row_hnum_of_cached_queries integerGrams directData pair0646 pair1202 646 1202 228 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0646
    pair_query1202 holo_map228 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 26 31 138 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0691 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    26 21 31 110 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0696 ordered_query1438 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 21 26 10 110 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2098
    ordered_query1752 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 21 10 138 2 26 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2103 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0647_0035 :
    rowColumnCheck integerGrams directData pair0647 35 = true :=
  row_decoded_column integerGrams directData pair0647 pair0035 35 pair_query0035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair0035 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0647 pair0035 10 32 0 35 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0647.permutations
    pair_query0035.permutations (row_hnum_of_cached_queries integerGrams directData pair0647 pair0035 647 35 100 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0647
    pair_query0035 holo_map100 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 35 32 204 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    35 0 32 168 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0705 ordered_query0032 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 35 10 168 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2144 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 35 0 10 204 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2179 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) )) scalar063_04)

theorem coefficient_0647_0294 :
    rowColumnCheck integerGrams directData pair0647 294 = true :=
  row_decoded_column integerGrams directData pair0647 pair0294 294 pair_query0294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair0294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0647 pair0294 10 32 4 36 0 0 0 0 0 pair_query0647.permutations pair_query0294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0647 pair0294 647 294 100 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0647 pair_query0294 holo_map100 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    4 36 32 200 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 36 4 32 172 3 5 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0706 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 36 10 172 3 8 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2148 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 36 4 10 200 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2180 ordered_query0278 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0647_0530 :
    rowColumnCheck integerGrams directData pair0647 530 = true :=
  row_decoded_column integerGrams directData pair0647 pair0530 530 pair_query0530.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair0530 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0647 pair0530 10 32 8 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0647.permutations
    pair_query0530.permutations (row_hnum_of_cached_queries integerGrams directData pair0647 pair0530 647 530 100 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0647
    pair_query0530 holo_map100 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 30 32 136 1 12 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0678 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    30 8 32 236 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0700 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 8 30 10 236 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2152
    ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 8 10 136 1 16 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2174 ordered_query0546 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0642
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0647_0589 :
    rowColumnCheck integerGrams directData pair0647 589 = true :=
  row_decoded_column integerGrams directData pair0647 pair0589 589 pair_query0589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair0589 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0647 pair0589 10 32 9 31 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0647.permutations
    pair_query0589.permutations (row_hnum_of_cached_queries integerGrams directData pair0647 pair0589 647 589 100 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0647
    pair_query0589 holo_map100 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 31 32 128 1 22 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0679 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0916 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 31 9 32 228 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0701 ordered_query0635 mixed_map228
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 9 31 10 228 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2153 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 31 9 10 128 1 26 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2175 ordered_query0613 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1072 (by decide +kernel) )) scalar063_00)

theorem coefficient_0647_0647 :
    rowColumnCheck integerGrams directData pair0647 647 = true :=
  row_decoded_column integerGrams directData pair0647 pair0647 647 pair_query0647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair0647 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0647
    pair0647 10 32 10 32 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0647.permutations pair_query0647.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0647 pair0647 647 647 100 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0647 pair_query0647 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 32 32 0 0 10 32 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0702 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32
    10 32 100 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0702 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 32 10 100 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2154 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 32 10 10 0 0 32 10 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2176 ordered_query0680 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2154 (by decide +kernel) )) scalar063_06)

theorem coefficient_0647_0704 :
    rowColumnCheck integerGrams directData pair0647 704 = true :=
  row_decoded_column integerGrams directData pair0647 pair0704 704 pair_query0704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair0704 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0647 pair0704 10 32 11 33 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0647.permutations
    pair_query0704.permutations (row_hnum_of_cached_queries integerGrams directData pair0647 pair0704 647 704 100 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0647
    pair_query0704 holo_map100 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 33 32 8 1 22 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0681 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0916 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    33 11 32 108 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0703 ordered_query0769 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 11 33 10 108 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2155
    ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 11 10 8 1 26 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2177 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1072
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0647_0760 :
    rowColumnCheck integerGrams directData pair0647 760 = true :=
  row_decoded_column integerGrams directData pair0647 pair0760 760 pair_query0760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair0760 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0647 pair0760 10 32 12 34 0 0 0 0 0 pair_query0647.permutations pair_query0760.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0647 pair0760 647 760 100 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0647 pair_query0760 holo_map100 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 34 32 140 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 34 12 32 232 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0704 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 34 10 232 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2156 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 12 10 140 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2178 ordered_query0814 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )) scalar065_10)

theorem coefficient_0647_0964 :
    rowColumnCheck integerGrams directData pair0647 964 = true :=
  row_decoded_column integerGrams directData pair0647 pair0964 964 pair_query0964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair0964 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0647 pair0964 10 32 16 28 0 0 0 0 0 pair_query0647.permutations pair_query0964.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0647 pair0964 647 964 100 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0647 pair_query0964 holo_map100 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    16 28 32 206 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 28 16 32 170 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0698 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 28 10 170 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2160 ordered_query1886 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 28 16 10 206 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2172
    ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0647_1159 :
    rowColumnCheck integerGrams directData pair0647 1159 = true :=
  row_decoded_column integerGrams directData pair0647 pair1159 1159 pair_query1159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair1159 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0647
    pair1159 10 32 20 29 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0647.permutations pair_query1159.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0647 pair1159 647 1159 100 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0647 pair_query1159 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 20 29 32 202 3 5 15 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0690 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 29 20 32 174 3 5 15 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0699 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 29 10 174 3 16 13 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2164 ordered_query1953
    mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 20 10 202 3 16 13 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2173 ordered_query1350 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0647_1199 :
    rowColumnCheck integerGrams directData pair0647 1199 = true :=
  row_decoded_column integerGrams directData pair0647 pair1199 1199 pair_query1199.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair1199 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0647 pair1199 10 32 21 23 0 0 0 0 0 pair_query0647.permutations pair_query1199.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0647 pair1199 647 1199 100 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0647 pair_query1199 holo_map100 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 21 23 32 138 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0691 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 23 21 32 238 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query1439 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 23 10 238 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2165 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 21 10 138 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2167 ordered_query1417 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0647_1248 :
    rowColumnCheck integerGrams directData pair0647 1248 = true :=
  row_decoded_column integerGrams directData pair0647 pair1248 1248 pair_query1248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair1248 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0647 pair1248 10 32 22 27 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0647.permutations
    pair_query1248.permutations (row_hnum_of_cached_queries integerGrams directData pair0647 pair1248 647 1248 100 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0647
    pair_query1248 holo_map100 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 27 32 142 3 5 15 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0692 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    27 22 32 234 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0697 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 27 10 234 3 16 13 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2166 ordered_query1819 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    27 22 10 142 3 16 13 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2171 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0301 (by decide +kernel) )) scalar063_02)

theorem coefficient_0647_1957 :
    rowColumnCheck integerGrams directData pair0647 1957 = true :=
  row_decoded_column integerGrams directData pair0647 pair1957 1957 pair_query1957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair1957 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0647 pair1957 10 32 42 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0647.permutations
    pair_query1957.permutations (row_hnum_of_cached_queries integerGrams directData pair0647 pair1957 647 1957 100 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0647
    pair_query1957 holo_map100 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 42 46 32 137 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0712 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    46 42 32 237 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0716 ordered_query2846 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 42 46 10 237 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2186
    ordered_query3092 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 46 42 10 137 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2190 ordered_query2824 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0647_2162 :
    rowColumnCheck integerGrams directData pair0647 2162 = true :=
  row_decoded_column integerGrams directData pair0647 pair2162 2162 pair_query2162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair2162 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0647 pair2162 10 32 52 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0647.permutations
    pair_query2162.permutations (row_hnum_of_cached_queries integerGrams directData pair0647 pair2162 647 2162 100 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0647
    pair_query2162 holo_map100 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 52 56 32 153 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0722 ordered_query3784 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    56 52 32 253 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0726 ordered_query3516 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 52 56 10 253 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2196
    ordered_query3762 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 56 52 10 153 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2200 ordered_query3494 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0647_2267 :
    rowColumnCheck integerGrams directData pair0647 2267 = true :=
  row_decoded_column integerGrams directData pair0647 pair2267 2267 pair_query2267.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0647 pair2267 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0647 pair2267 10 32 62 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0647.permutations
    pair_query2267.permutations (row_hnum_of_cached_queries integerGrams directData pair0647 pair2267 647 2267 100 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0647
    pair_query2267 holo_map100 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 62 66 32 152 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0732 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 66 62 32 252 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0736 ordered_query4186 First066Data.first066_mixed_map252
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 62 66 10 252 4 1 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2206 ordered_query4432 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 66 62 10 152 2 7 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2210 ordered_query4164
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208 (by decide +kernel) )) scalar063_05)

theorem coefficient_0648_0101 :
    rowColumnCheck integerGrams directData pair0648 101 = true :=
  row_decoded_column integerGrams directData pair0648 pair0101 101 pair_query0101.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair0101 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0648 pair0101 10 33 1 35 0 0 0 0 0 pair_query0648.permutations pair_query0101.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0648 pair0101 648 101 108 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0648 pair_query0101 holo_map108 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1 35
    33 196 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 35 1 33 168 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0705 ordered_query0100 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 1 35 10 168 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2212 ordered_query2355
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 1 10 196 2 4 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2246 ordered_query0077 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0648_0356 :
    rowColumnCheck integerGrams directData pair0648 356 = true :=
  row_decoded_column integerGrams directData pair0648 pair0356 356 pair_query0356.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair0356 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0648 pair0356 10 33 5 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0648.permutations
    pair_query0356.permutations (row_hnum_of_cached_queries integerGrams directData pair0648 pair0356 648 356 108 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0648
    pair_query0356 holo_map108 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 36 33 192 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    36 5 33 172 3 5 3 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0706 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 36 10 172 3 10 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2216
    ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 5 10 192 2 4 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2247 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0648_0531 :
    rowColumnCheck integerGrams directData pair0648 531 = true :=
  row_decoded_column integerGrams directData pair0648 pair0531 531 pair_query0531.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair0531 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0648 pair0531 10 33 8 31 0 0 0 0 0 pair_query0648.permutations pair_query0531.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0648 pair0531 648 531 108 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0648 pair_query0531 holo_map108 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 8 31
    33 136 1 12 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0678 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 31 8 33 228 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0701 ordered_query0569 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 8 31 10 228 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2219 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 8 10 136 1 36 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2242 ordered_query0546 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1442 (by decide +kernel) )) scalar065_10)

theorem coefficient_0648_0588 :
    rowColumnCheck integerGrams directData pair0648 588 = true :=
  row_decoded_column integerGrams directData pair0648 pair0588 588 pair_query0588.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair0588 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0648 pair0588 10 33 9 30 0 0 0 0 0 pair_query0648.permutations pair_query0588.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0648 pair0588 648 588 108 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0648 pair_query0588 holo_map108 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 9 30
    33 128 1 22 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0679 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0886 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 30 9 33 236 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query0636 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 9 30 10 236 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2220 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 9 10 128 1 16 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2241 ordered_query0613
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0648_0648 :
    rowColumnCheck integerGrams directData pair0648 648 = true :=
  row_decoded_column integerGrams directData pair0648 pair0648 648 pair_query0648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair0648 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0648
    pair0648 10 33 10 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0648.permutations pair_query0648.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0648 pair0648 648 648 108 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0648 pair_query0648 holo_map108 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 33 33 0 0 10 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0680
    ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0703 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 33 10 33 108 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0703 ordered_query0703 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 10 33 10 108 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2221 ordered_query2221
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 10 10 0 0 33 10 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2221 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0648_0703 :
    rowColumnCheck integerGrams directData pair0648 703 = true :=
  row_decoded_column integerGrams directData pair0648 pair0703 703 pair_query0703.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair0703 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0648
    pair0703 10 33 11 32 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0648.permutations pair_query0703.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0648 pair0703 648 703 108 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0648 pair_query0703 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 11 32 33 8 1 22 26 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0681 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0906 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 32 11 33 100 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0702 ordered_query0770 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 32 10 100 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2222
    ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 11 10 8 1 36 32 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2243 ordered_query0747 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1472
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0648_0814 :
    rowColumnCheck integerGrams directData pair0648 814 = true :=
  row_decoded_column integerGrams directData pair0648 pair0814 814 pair_query0814.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair0814 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0648
    pair0814 10 33 13 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0648.permutations pair_query0814.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0648 pair0814 648 814 108 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0648 pair_query0814 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 34 33 132 2 22 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0683 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 34 13 33 232 3 5 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0704 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 34 10 232 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2224 ordered_query2288
    mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 34 13 10 132 2 4 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2245 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) )) scalar056_06)

theorem coefficient_0648_1014 :
    rowColumnCheck integerGrams directData pair0648 1014 = true :=
  row_decoded_column integerGrams directData pair0648 pair1014 1014 pair_query1014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair1014 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0648 pair1014 10 33 17 28 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0648.permutations
    pair_query1014.permutations (row_hnum_of_cached_queries integerGrams directData pair0648 pair1014 648 1014 108 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0648
    pair_query1014 holo_map108 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 28 33 198 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0687 ordered_query1909 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    28 17 33 170 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0698 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 28 10 170 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2228
    ordered_query1886 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 28 17 10 198 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2239 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0648_1200 :
    rowColumnCheck integerGrams directData pair0648 1200 = true :=
  row_decoded_column integerGrams directData pair0648 pair1200 1200 pair_query1200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0648 pair1200 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0648
    pair1200 10 33 21 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0648.permutations pair_query1200.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0648 pair1200 648 1200 108 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0648 pair_query1200 holo_map108
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 21 24 33 138 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0691 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 24 21 33 230 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0694 ordered_query1440 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 21 24 10 230 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2232 ordered_query1618
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 21 10 138 2 27 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2235 ordered_query1417 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0649_0167 :
    rowColumnCheck integerGrams directData pair0649 167 = true :=
  row_decoded_column integerGrams directData pair0649 pair0167 167 pair_query0167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair0167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0649 pair0167 10 34 2 36 0 0 0 0 0 pair_query0649.permutations pair_query0167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0649 pair0167 649 167 232 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0649 pair_query0167 holo_map232 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2
    36 34 68 1 12 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 36 2 34 172 3 5 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0706 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 36 10 172 3 11 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2280 ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 2 10 68 1 26 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2314 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1042 (by decide +kernel) )) scalar065_10)

theorem coefficient_0649_0416 :
    rowColumnCheck integerGrams directData pair0649 416 = true :=
  row_decoded_column integerGrams directData pair0649 pair0416 416 pair_query0416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair0416 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0649
    pair0416 10 34 6 35 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0649.permutations pair_query0416.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0649 pair0416 649 416 232 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0649 pair_query0416
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 35 34 64 1 22 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0676 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0906 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    35 6 34 168 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0705 ordered_query0436 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 6 35 10 168 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2284 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 35 6 10 64 1 36 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2313 ordered_query0412 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1472 (by decide +kernel) )) scalar036_01)

theorem coefficient_0649_0649 :
    rowColumnCheck integerGrams directData pair0649 649 = true :=
  row_decoded_column integerGrams directData pair0649 pair0649 649 pair_query0649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair0649 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0649
    pair0649 10 34 10 34 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0649.permutations pair_query0649.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0649 pair0649 649 649 232 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0649 pair_query0649 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 34 34 0 0 10 34 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0704 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 34
    10 34 232 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0704 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 34 10 232 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2288
    ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 10 10 0 0 34 10 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2312 ordered_query0680 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2288 (by decide +kernel) )) scalar056_13)

theorem coefficient_0649_0758 :
    rowColumnCheck integerGrams directData pair0649 758 = true :=
  row_decoded_column integerGrams directData pair0649 pair0758 758 pair_query0758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair0758 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0649 pair0758 10 34 12 32 0 0 0 0 0 pair_query0649.permutations pair_query0758.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0649 pair0758 649 758 232 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0649 pair_query0758 holo_map232 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    12 32 34 140 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0682 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 32 12 34 100 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0702 ordered_query0838 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 32 10 100 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2290 ordered_query2154
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 12 10 140 2 13 24 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2310 ordered_query0814 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )) scalar065_10)

theorem coefficient_0649_0813 :
    rowColumnCheck integerGrams directData pair0649 813 = true :=
  row_decoded_column integerGrams directData pair0649 pair0813 813 pair_query0813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair0813 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0649
    pair0813 10 34 13 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0649.permutations pair_query0813.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0649 pair0813 649 813 232 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0649 pair_query0813
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 13 33 34 132 2 22 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0683 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    33 13 34 108 3 3 6 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0703 ordered_query0905 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 13 33 10 108 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2291
    ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 13 10 132 2 13 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2311 ordered_query0881 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0649_0863 :
    rowColumnCheck integerGrams directData pair0649 863 = true :=
  row_decoded_column integerGrams directData pair0649 pair0863 863 pair_query0863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair0863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0649 pair0863 10 34 14 30 0 0 0 0 0 pair_query0649.permutations pair_query0863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0649 pair0863 649 863 232 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0649 pair_query0863 holo_map232 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    14 30 34 4 1 22 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0684 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0886 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 30 14 34 236 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query0972 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 14 30 10 236 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2292 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 14 10 4 1 16 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2308 ordered_query0948 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0649_0916 :
    rowColumnCheck integerGrams directData pair0649 916 = true :=
  row_decoded_column integerGrams directData pair0649 pair0916 916 pair_query0916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair0916 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0649 pair0916 10 34 15 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0649.permutations
    pair_query0916.permutations (row_hnum_of_cached_queries integerGrams directData pair0649 pair0916 649 916 232 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0649
    pair_query0916 holo_map232 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 15 31 34 12 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0685 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    31 15 34 228 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0701 ordered_query1039 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 15 31 10 228 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2293 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    31 15 10 12 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2309 ordered_query1015 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0391 (by decide +kernel) )) scalar056_02)

theorem coefficient_0649_1064 :
    rowColumnCheck integerGrams directData pair0649 1064 = true :=
  row_decoded_column integerGrams directData pair0649 pair1064 1064 pair_query1064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair1064 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0649 pair1064 10 34 18 29 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0649.permutations
    pair_query1064.permutations (row_hnum_of_cached_queries integerGrams directData pair0649 pair1064 649 1064 232 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0649
    pair_query1064 holo_map232 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 18 29 34 70 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0688 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    29 18 34 174 3 5 14 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0699 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 29 10 174 3 17 13 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2296
    ordered_query1953 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 18 10 70 2 26 12 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2307 ordered_query1216 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0649_1246 :
    rowColumnCheck integerGrams directData pair0649 1246 = true :=
  row_decoded_column integerGrams directData pair0649 pair1246 1246 pair_query1246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0649 pair1246 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0649
    pair1246 10 34 22 25 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0649.permutations pair_query1246.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0649 pair1246 649 1246 232 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0649 pair_query1246
    holo_map232 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 22 25 34 142 3 5 14 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0692 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    25 22 34 102 2 3 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0695 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 22 25 10 102 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2300
    ordered_query1685 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 22 10 142 3 17 13 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2303 ordered_query1484 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0650_0032 :
    rowColumnCheck integerGrams directData pair0650 32 = true :=
  row_decoded_column integerGrams directData pair0650 pair0032 32 pair_query0032.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair0032 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0650 pair0032 10 35 0 32 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0650.permutations
    pair_query0032.permutations (row_hnum_of_cached_queries integerGrams directData pair0650 pair0032 650 32 168 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0650
    pair_query0032 holo_map168 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 0 32 35 204 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0670 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    32 0 35 100 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0702 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 32 10 100 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2345 ordered_query2154 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 32 0 10 204 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2377 ordered_query0010 mixed_map204 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) )) scalar063_04)

theorem coefficient_0650_0099 :
    rowColumnCheck integerGrams directData pair0650 99 = true :=
  row_decoded_column integerGrams directData pair0650 pair0099 99 pair_query0099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair0099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0650 pair0099 10 35 1 33 0 0 0 0 0 pair_query0650.permutations pair_query0099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0650 pair0099 650 99 168 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0650 pair_query0099 holo_map168 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 1
    33 35 196 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0671 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 33 1 35 108 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0703 ordered_query0102 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 1 33 10 108 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2346 ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 1 10 196 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2378 ordered_query0077 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0650_0161 :
    rowColumnCheck integerGrams directData pair0650 161 = true :=
  row_decoded_column integerGrams directData pair0650 pair0161 161 pair_query0161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair0161 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0650 pair0161 10 35 2 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0650.permutations
    pair_query0161.permutations (row_hnum_of_cached_queries integerGrams directData pair0650 pair0161 650 161 168 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0650
    pair_query0161 holo_map168 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 30 35 68 1 12 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0672 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    30 2 35 236 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0700 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 2 30 10 236 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2347
    ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 2 10 68 1 16 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2375 ordered_query0144 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0642
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0650_0226 :
    rowColumnCheck integerGrams directData pair0650 226 = true :=
  row_decoded_column integerGrams directData pair0650 pair0226 226 pair_query0226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair0226 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0650 pair0226 10 35 3 31 0 0 0 0 0 pair_query0650.permutations pair_query0226.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0650 pair0226 650 226 168 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0650 pair_query0226 holo_map168 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    3 31 35 76 2 18 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0673 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 31 3 35 228 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0701 ordered_query0236 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 3 31 10 228 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2348 ordered_query2087 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 3 10 76 2 13 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2376 ordered_query0211 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0650_0415 :
    rowColumnCheck integerGrams directData pair0650 415 = true :=
  row_decoded_column integerGrams directData pair0650 pair0415 415 pair_query0415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair0415 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0650 pair0415 10 35 6 34 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0650.permutations
    pair_query0415.permutations (row_hnum_of_cached_queries integerGrams directData pair0650 pair0415 650 415 168 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0650
    pair_query0415 holo_map168 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 34 35 64 1 22 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0676 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0916 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 34 6 35 232 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0704 ordered_query0437 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 34 10 232 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2351 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 34 6 10 64 1 26 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2379 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1072 (by decide +kernel) )) scalar063_00)

theorem coefficient_0650_0650 :
    rowColumnCheck integerGrams directData pair0650 650 = true :=
  row_decoded_column integerGrams directData pair0650 pair0650 650 pair_query0650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair0650 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0650
    pair0650 10 35 10 35 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0650.permutations pair_query0650.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0650 pair0650 650 650 168 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0650 pair_query0650 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 10 35 35 0 0 10 35 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0680 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0705 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 35
    10 35 168 2 3 3 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0705 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 35 10 168 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2355 ordered_query2355 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 35 10 10 0 0 35 10 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2380 ordered_query0680 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2355 (by decide +kernel) )) scalar063_06)

theorem coefficient_0650_0869 :
    rowColumnCheck integerGrams directData pair0650 869 = true :=
  row_decoded_column integerGrams directData pair0650 pair0869 869 pair_query0869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair0869 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0650 pair0869 10 35 14 36 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0650.permutations
    pair_query0869.permutations (row_hnum_of_cached_queries integerGrams directData pair0650 pair0869 650 869 168 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0650
    pair_query0869 holo_map168 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 14 36 35 4 1 22 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0684 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0916 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    36 14 35 172 3 5 6 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0706 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 36 10 172 3 12 13 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2359
    ordered_query2422 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 14 10 4 1 26 32 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2381 ordered_query0948 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1072
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0650_0961 :
    rowColumnCheck integerGrams directData pair0650 961 = true :=
  row_decoded_column integerGrams directData pair0650 pair0961 961 pair_query0961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair0961 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0650 pair0961 10 35 16 25 0 0 0 0 0 pair_query0650.permutations pair_query0961.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0650 pair0961 650 961 168 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0650 pair_query0961 holo_map168 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    16 25 35 206 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0686 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 25 16 35 102 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0695 ordered_query1107 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 25 10 102 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2361 ordered_query1685 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 16 10 206 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2370
    ordered_query1082 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0650_1012 :
    rowColumnCheck integerGrams directData pair0650 1012 = true :=
  row_decoded_column integerGrams directData pair0650 pair1012 1012 pair_query1012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair1012 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0650
    pair1012 10 35 17 26 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0650.permutations pair_query1012.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0650 pair1012 650 1012 168 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0650 pair_query1012 holo_map168
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 17 26 35 198 3 3 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0687 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 26 17 35 110 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0696 ordered_query1174 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 17 26 10 110 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2362 ordered_query1752
    mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 26 17 10 198 3 17 10 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2371 ordered_query1149 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0650_1058 :
    rowColumnCheck integerGrams directData pair0650 1058 = true :=
  row_decoded_column integerGrams directData pair0650 pair1058 1058 pair_query1058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair1058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0650 pair1058 10 35 18 23 0 0 0 0 0 pair_query0650.permutations pair_query1058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0650 pair1058 650 1058 168 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0650 pair_query1058 holo_map168 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    10 18 23 35 70 2 3 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0688 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 23 18 35 238 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0693 ordered_query1241 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 18 23 10 238 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2363 ordered_query1551 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 18 10 70 2 25 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2368 ordered_query1216 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )) scalar065_10)

theorem coefficient_0650_1107 :
    rowColumnCheck integerGrams directData pair0650 1107 = true :=
  row_decoded_column integerGrams directData pair0650 pair1107 1107 pair_query1107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair1107 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0650 pair1107 10 35 19 24 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0650.permutations
    pair_query1107.permutations (row_hnum_of_cached_queries integerGrams directData pair0650 pair1107 650 1107 168 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0650
    pair_query1107 holo_map168 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 19 24 35 78 3 3 14 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0689 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    24 19 35 230 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0694 ordered_query1308 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 19 24 10 230 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2364 ordered_query1618 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    24 19 10 78 3 17 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2369 ordered_query1283 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0316 (by decide +kernel) )) scalar063_02)

theorem coefficient_0650_1879 :
    rowColumnCheck integerGrams directData pair0650 1879 = true :=
  row_decoded_column integerGrams directData pair0650 pair1879 1879 pair_query1879.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair1879 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0650 pair1879 10 35 39 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0650.permutations
    pair_query1879.permutations (row_hnum_of_cached_queries integerGrams directData pair0650 pair1879 650 1879 168 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0650
    pair_query1879 holo_map168 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 39 46 35 69 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0709 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    46 39 35 237 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0716 ordered_query2648 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 39 46 10 237 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2384
    ordered_query3092 mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46 39 10 69 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2391 ordered_query2623 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0650_2114 :
    rowColumnCheck integerGrams directData pair0650 2114 = true :=
  row_decoded_column integerGrams directData pair0650 pair2114 2114 pair_query2114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair2114 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0650 pair2114 10 35 49 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0650.permutations
    pair_query2114.permutations (row_hnum_of_cached_queries integerGrams directData pair0650 pair2114 650 2114 168 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0650
    pair_query2114 holo_map168 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 49 56 35 85 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0719 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    56 49 35 253 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0726 ordered_query3318 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 49 56 10 253 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2394
    ordered_query3762 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56 49 10 85 2 7 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2401 ordered_query3293 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0650_2249 :
    rowColumnCheck integerGrams directData pair0650 2249 = true :=
  row_decoded_column integerGrams directData pair0650 pair2249 2249 pair_query2249.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0650 pair2249 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0650 pair2249 10 35 59 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0650.permutations
    pair_query2249.permutations (row_hnum_of_cached_queries integerGrams directData pair0650 pair2249 650 2249 168 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0650
    pair_query2249 holo_map168 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 59 66 35 84 2 3 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0729 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0100 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 66 59 35 252 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0736 ordered_query3988 First066Data.first066_mixed_map252
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 59 66 10 252 4 2 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2404 ordered_query4432 First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 66 59 10 84 2 7 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2411 ordered_query3963
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0208 (by decide +kernel) )) scalar063_05)

theorem coefficient_0651_0165 :
    rowColumnCheck integerGrams directData pair0651 165 = true :=
  row_decoded_column integerGrams directData pair0651 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair0165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0651 pair0165 10 36 2 34 0 0 0 0 0 pair_query0651.permutations pair_query0165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0651 pair0165 651 165 172 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0651 pair_query0165 holo_map172 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 2 34
    36 68 1 12 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0672 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 34 2 36 232 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0704 ordered_query0170 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 2 34 10 232 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2414 ordered_query2288 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 2 10 68 1 36 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2446 ordered_query0144 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1442 (by decide +kernel) )) scalar065_10)

theorem coefficient_0651_0290 :
    rowColumnCheck integerGrams directData pair0651 290 = true :=
  row_decoded_column integerGrams directData pair0651 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair0290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0651 pair0290 10 36 4 32 0 0 0 0 0 pair_query0651.permutations pair_query0290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0651 pair0290 651 290 172 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0651 pair_query0290 holo_map172 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 4 32
    36 200 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0674 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 10 32 4 36 100 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0702 ordered_query0304 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 32 10 100 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2416 ordered_query2154
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 32 4 10 200 2 13 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2444 ordered_query0278 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )) scalar065_10)

theorem coefficient_0651_0353 :
    rowColumnCheck integerGrams directData pair0651 353 = true :=
  row_decoded_column integerGrams directData pair0651 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair0353 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0651 pair0353 10 36 5 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0651.permutations
    pair_query0353.permutations (row_hnum_of_cached_queries integerGrams directData pair0651 pair0353 651 353 172 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0651
    pair_query0353 holo_map172 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 5 33 36 192 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0675 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10
    33 5 36 108 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0703 ordered_query0371 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 5 33 10 108 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2417
    ordered_query2221 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 5 10 192 2 13 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2445 ordered_query0345 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0651_0411 :
    rowColumnCheck integerGrams directData pair0651 411 = true :=
  row_decoded_column integerGrams directData pair0651 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair0411 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0651 pair0411 10 36 6 30 0 0 0 0 0 pair_query0651.permutations pair_query0411.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0651 pair0411 651 411 172 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0651 pair_query0411 holo_map172 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 6 30
    36 64 1 22 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0676 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0886 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 10 30 6 36 236 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0700 ordered_query0438 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 6 30 10 236 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2418 ordered_query2020 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 6 10 64 1 16 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2442 ordered_query0412 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0672 (by decide +kernel) )) scalar065_10)

theorem coefficient_0651_0472 :
    rowColumnCheck integerGrams directData pair0651 472 = true :=
  row_decoded_column integerGrams directData pair0651 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0651 pair0472 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0651
    pair0472 10 36 7 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0651.permutations pair_query0472.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0651 pair0472 651 472 172 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0651 pair_query0472 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 7 31 36 72 2 22 4 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0677 ordered_query2113 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 10 31 7 36 228 3 3 5 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0701 ordered_query0505 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 7 31 10 228 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2419 ordered_query2087
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 31 7 10 72 2 13 27 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2443 ordered_query0479 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) )) scalar056_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
