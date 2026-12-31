/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch012
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch012.coefficient_0128_0128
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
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

theorem coefficient_0128_0128 :
    rowColumnCheck integerGrams directData pair0128 128 = true :=
  row_decoded_column integerGrams directData pair0128 pair0128 128 pair_query0128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair0128 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0128 pair0128 1 62 1 62 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0128.permutations
    pair_query0128.permutations (row_hnum_of_cached_queries integerGrams directData pair0128 pair0128 128 128 92 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0128
    pair_query0128 holo_map092 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 62 62 0 0 1 62 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query4216 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0129 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 62 1 62 92 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0129 ordered_query0129 mixed_map092 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 1 62 1 92 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4155 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62
    62 1 1 0 0 62 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4216 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4155 (by decide +kernel) )) scalar030_06)

theorem coefficient_0128_0383 :
    rowColumnCheck integerGrams directData pair0128 383 = true :=
  row_decoded_column integerGrams directData pair0128 pair0383 383 pair_query0383.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair0383 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0128 pair0383 1 62 5 63 0 0 0 0 0 pair_query0128.permutations pair_query0383.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0128 pair0383 128 383 92 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0128 pair_query0383 holo_map092 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    63 62 4 1 1 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query4283 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 63 5 62 88 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0130 ordered_query0397 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 62 5 63 1 88 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4159 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 63 5 1 4 1 29 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4217 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0128_0558 :
    rowColumnCheck integerGrams directData pair0128 558 = true :=
  row_decoded_column integerGrams directData pair0128 pair0558 558 pair_query0558.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair0558 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0128
    pair0558 1 62 8 58 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0128.permutations pair_query0558.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0128 pair0558 128 558 92 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0128 pair_query0558 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 8 58 62 76 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0075 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58 8 62 16 1 1 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0125 ordered_query0598 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 8 58 1 16 1 15 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4162
    ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0611 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 8 1 76 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4212 ordered_query0537 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0128_0615 :
    rowColumnCheck integerGrams directData pair0128 615 = true :=
  row_decoded_column integerGrams directData pair0128 pair0615 615 pair_query0615.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair0615 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0128
    pair0615 1 62 9 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0128.permutations pair_query0615.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0128 pair0615 128 615 92 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0128 pair_query0615 holo_map092
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9 57 62 68 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0076 ordered_query3881 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57 9 62 24 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0124 ordered_query0665 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 9 57 1 24 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4163
    ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 57 9 1 68 1 19 11 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4211 ordered_query0604 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0771
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0128_0675 :
    rowColumnCheck integerGrams directData pair0128 675 = true :=
  row_decoded_column integerGrams directData pair0128 pair0675 675 pair_query0675.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair0675 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0128 pair0675 1 62 10 60 0 0 0 0 0 pair_query0128.permutations pair_query0675.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0128 pair0675 128 675 92 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0128 pair_query0675 holo_map092 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 10 60
    62 196 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0077 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 60 10 62 152 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query0732 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 10 60 1 152 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4164 ordered_query4021 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 10 1 196 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4214 ordered_query0671 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0128_0730 :
    rowColumnCheck integerGrams directData pair0128 730 = true :=
  row_decoded_column integerGrams directData pair0128 pair0730 730 pair_query0730.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair0730 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0128 pair0730 1 62 11 59 0 0 0 0 0 pair_query0128.permutations pair_query0730.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0128 pair0730 128 730 92 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0128 pair_query0730 holo_map092 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 11 59
    62 204 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0078 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 59 11 62 144 2 9 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query0799 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 11 59 1 144 2 12 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4165 ordered_query3954 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 11 1 204 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4213 ordered_query0738 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0128_0841 :
    rowColumnCheck integerGrams directData pair0128 841 = true :=
  row_decoded_column integerGrams directData pair0128 pair0841 841 pair_query0841.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair0841 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0128 pair0841 1 62 13 61 0 0 0 0 0 pair_query0128.permutations pair_query0841.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0128 pair0841 128 841 92 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0128 pair_query0841 holo_map092 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13
    61 62 64 1 1 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0080 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 61 13 62 28 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query0933 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 13 61 1 28 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4167 ordered_query4088 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 13 1 64 1 29 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4215 ordered_query0872 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0128_1857 :
    rowColumnCheck integerGrams directData pair0128 1857 = true :=
  row_decoded_column integerGrams directData pair0128 pair1857 1857 pair_query1857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair1857 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0128 pair1857 1 62 38 52 0 0 0 0 0 pair_query0128.permutations pair_query1857.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0128 pair1857 128 1857 92 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0128 pair_query1857 holo_map092 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    52 62 1 1 1 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query3546 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0065 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 52 38 62 93 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0119 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 52 1 93 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4192 ordered_query3485 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 52 38 1 1 1 35 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4206 ordered_query2547
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0128_1959 :
    rowColumnCheck integerGrams directData pair0128 1959 = true :=
  row_decoded_column integerGrams directData pair0128 pair1959 1959 pair_query1959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0128 pair1959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0128 pair1959 1 62 42 48 0 0 0 0 0 pair_query0128.permutations pair_query1959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0128 pair1959 128 1959 92 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0128 pair_query1959 holo_map092 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 42
    48 62 77 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0109 ordered_query3278 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 48 42 62 17 1 1 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query2876 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 42 48 1 17 1 35 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4196 ordered_query3217 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 48 42 1 77 3 17 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4202
    ordered_query2815 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0129_0129 :
    rowColumnCheck integerGrams directData pair0129 129 = true :=
  row_decoded_column integerGrams directData pair0129 pair0129 129 pair_query0129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair0129 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0129 pair0129 1 63 1 63 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0129.permutations
    pair_query0129.permutations (row_hnum_of_cached_queries integerGrams directData pair0129 pair0129 129 129 88 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0129
    pair_query0129 holo_map088 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 63 63 0 0 1 63 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0130 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 63 1 63 88 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0130 ordered_query0130 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 1 63 1 88 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query4222 ordered_query4222 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    63 1 1 0 0 63 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4284 ordered_query0068 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4222 (by decide +kernel) )) scalar030_06)

theorem coefficient_0129_0382 :
    rowColumnCheck integerGrams directData pair0129 382 = true :=
  row_decoded_column integerGrams directData pair0129 pair0382 382 pair_query0382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair0382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0129 pair0382 1 63 5 62 0 0 0 0 0 pair_query0129.permutations pair_query0382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0129 pair0382 129 382 88 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0129 pair_query0382 holo_map088 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 5
    62 63 4 1 1 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0072 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 62 5 63 92 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0129 ordered_query0398 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 63 5 62 1 92 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4226 ordered_query4155 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 5 1 4 1 39 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query0336 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0129_0619 :
    rowColumnCheck integerGrams directData pair0129 619 = true :=
  row_decoded_column integerGrams directData pair0129 pair0619 619 pair_query0619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair0619 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0129 pair0619 1 63 9 61 0 0 0 0 0 pair_query0129.permutations pair_query0619.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0129 pair0619 129 619 88 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0129 pair_query0619 holo_map088 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 9
    61 63 68 1 1 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0076 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 61 9 63 28 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0128 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 61 1 28 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4230 ordered_query4088 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 9 1 68 1 39 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query0604 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0129_0784 :
    rowColumnCheck integerGrams directData pair0129 784 = true :=
  row_decoded_column integerGrams directData pair0129 pair0784 784 pair_query0784.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair0784 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0129
    pair0784 1 63 12 58 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0129.permutations pair_query0784.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0129 pair0784 129 784 88 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0129 pair_query0784 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 12 58 63 72 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0079 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58 12 63 16 1 1 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0125 ordered_query0867 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 12 58 1 16 1 16 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4233
    ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 58 12 1 72 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4279 ordered_query0805 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0129_0837 :
    rowColumnCheck integerGrams directData pair0129 837 = true :=
  row_decoded_column integerGrams directData pair0129 pair0837 837 pair_query0837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair0837 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0129
    pair0837 1 63 13 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0129.permutations pair_query0837.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0129 pair0837 129 837 88 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0129 pair_query0837 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 13 57 63 64 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0080 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57 13 63 24 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0124 ordered_query0934 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 13 57 1 24 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4234
    ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 13 1 64 1 19 11 40
    1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4278 ordered_query0872 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0771
    (by decide +kernel) )) scalar030_03)

theorem coefficient_0129_0893 :
    rowColumnCheck integerGrams directData pair0129 893 = true :=
  row_decoded_column integerGrams directData pair0129 pair0893 893 pair_query0893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair0893 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0129 pair0893 1 63 14 60 0 0 0 0 0 pair_query0129.permutations pair_query0893.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0129 pair0893 129 893 88 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0129 pair_query0893 holo_map088 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 14 60
    63 192 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0081 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 60 14 63 152 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 60 1 152 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4235 ordered_query4021 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 14 1 192 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4281 ordered_query0939 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0129_0944 :
    rowColumnCheck integerGrams directData pair0129 944 = true :=
  row_decoded_column integerGrams directData pair0129 pair0944 944 pair_query0944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair0944 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0129 pair0944 1 63 15 59 0 0 0 0 0 pair_query0129.permutations pair_query0944.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0129 pair0944 129 944 88 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0129 pair_query0944 holo_map088 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 15 59
    63 200 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0082 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 59 15 63 144 2 9 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0256 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 59 1 144 2 13 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4236 ordered_query3954 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0382 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 15 1 200 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4280 ordered_query1006 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0129_1858 :
    rowColumnCheck integerGrams directData pair0129 1858 = true :=
  row_decoded_column integerGrams directData pair0129 pair1858 1858 pair_query1858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair1858 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0129 pair1858 1 63 38 53 0 0 0 0 0 pair_query0129.permutations pair_query1858.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0129 pair1858 129 1858 88 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0129 pair_query1858 holo_map088 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    53 63 1 1 1 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 53 38 63 89 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0120 ordered_query2609 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 38 53 1 89 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4259 ordered_query3552 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 53 38 1 1 1 36 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4274 ordered_query2547
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1451 (by decide +kernel) )) scalar065_10)

theorem coefficient_0129_1983 :
    rowColumnCheck integerGrams directData pair0129 1983 = true :=
  row_decoded_column integerGrams directData pair0129 pair1983 1983 pair_query1983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0129 pair1983 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0129 pair1983 1 63 43 48 0 0 0 0 0 pair_query0129.permutations pair_query1983.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0129 pair1983 129 1983 88 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0129 pair_query1983 holo_map088 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 43
    48 63 73 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0110 ordered_query3279 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 48 43 63 17 1 1 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 43 48 1 17 1 36 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4264 ordered_query3217 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 48 43 1 73 3 17 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4269
    ordered_query2882 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0130_0130 :
    rowColumnCheck integerGrams directData pair0130 130 = true :=
  row_decoded_column integerGrams directData pair0130 pair0130 130 pair_query0130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair0130 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0130 pair0130 1 64 1 64 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0130.permutations
    pair_query0130.permutations (row_hnum_of_cached_queries integerGrams directData pair0130 pair0130 130 130 26 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0130
    pair_query0130 holo_map026 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 64 64 0 0 1 64 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0131 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 64 1 64 26 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0131 ordered_query0131 First066Data.first066_mixed_map026
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 1 64 1 26 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4289 ordered_query4289 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 64 1 1 0 0 64 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4352 ordered_query0068
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4289 (by decide +kernel) )) scalar030_06)

theorem coefficient_0130_0994 :
    rowColumnCheck integerGrams directData pair0130 994 = true :=
  row_decoded_column integerGrams directData pair0130 pair0994 994 pair_query0994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair0994 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0130
    pair0994 1 64 16 58 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0130.permutations pair_query0994.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0130 pair0994 130 994 26 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0130 pair_query0994 holo_map026
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 16 58 64 10 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0083 ordered_query3950 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58 16 64 16 1 1 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0125 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 16 58 1 16 1 17 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4304
    ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 58 16 1 10 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4346 ordered_query1073 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0130_1043 :
    rowColumnCheck integerGrams directData pair0130 1043 = true :=
  row_decoded_column integerGrams directData pair0130 pair1043 1043 pair_query1043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair1043 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0130
    pair1043 1 64 17 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0130.permutations pair_query1043.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0130 pair1043 130 1043 26 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0130 pair_query1043 holo_map026
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17 57 64 2 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0084 ordered_query3883 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57
    17 64 24 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0124 ordered_query1203 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 17 57 1 24 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query4305 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57
    17 1 2 1 19 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4345 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0771 (by decide +kernel) )) scalar030_03)

theorem coefficient_0130_1095 :
    rowColumnCheck integerGrams directData pair0130 1095 = true :=
  row_decoded_column integerGrams directData pair0130 pair1095 1095 pair_query1095.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair1095 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0130 pair1095 1 64 18 60 0 0 0 0 0 pair_query0130.permutations pair_query1095.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0130 pair1095 130 1095 26 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0130 pair_query1095 holo_map026 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 18 60
    64 130 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0085 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 60 18 64 152 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query1270 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18 60 1 152 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4306 ordered_query4021 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 18 1 130 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4348 ordered_query1207 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0130_1142 :
    rowColumnCheck integerGrams directData pair0130 1142 = true :=
  row_decoded_column integerGrams directData pair0130 pair1142 1142 pair_query1142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair1142 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0130 pair1142 1 64 19 59 0 0 0 0 0 pair_query0130.permutations pair_query1142.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0130 pair1142 130 1142 26 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0130 pair_query1142 holo_map026 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 19 59
    64 138 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0086 ordered_query4017 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 59 19 64 144 2 9 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query1337 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0257 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19 59 1 144 2 14 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4307 ordered_query3954 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0410 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 59 19 1 138 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4347 ordered_query1274 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0130_1374 :
    rowColumnCheck integerGrams directData pair0130 1374 = true :=
  row_decoded_column integerGrams directData pair0130 pair1374 1374 pair_query1374.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair1374 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0130 pair1374 1 64 24 66 0 0 0 0 0 pair_query0130.permutations pair_query1374.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0130 pair1374 130 1374 26 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0130 pair_query1374 holo_map026 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24 66
    64 34 1 1 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0091 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 66 24 64 56 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0133 ordered_query1672 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 24 66 1 56 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4312 ordered_query4423
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 66 24 1 34 1 29 11 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4354 ordered_query1609 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0130_1646 :
    rowColumnCheck integerGrams directData pair0130 1646 = true :=
  row_decoded_column integerGrams directData pair0130 pair1646 1646 pair_query1646.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair1646 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0130 pair1646 1 64 31 65 0 0 0 0 0 pair_query0130.permutations pair_query1646.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0130 pair1646 130 1646 26 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0130 pair_query1646 holo_map026 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31 65
    64 32 1 1 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0098 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 65 31 64 58 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0132 ordered_query2141 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 31 65 1 58 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4319 ordered_query4356
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 31 1 32 1 39 11 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4353 ordered_query2078 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0130_1859 :
    rowColumnCheck integerGrams directData pair0130 1859 = true :=
  row_decoded_column integerGrams directData pair0130 pair1859 1859 pair_query1859.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair1859 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0130 pair1859 1 64 38 54 0 0 0 0 0 pair_query0130.permutations pair_query1859.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0130 pair1859 130 1859 26 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0130 pair_query1859 holo_map026 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    54 64 1 1 1 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0067 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 54 38 64 27 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0121 ordered_query2610 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 38 54 1 27 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4326 ordered_query3619 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 54 38 1 1 1 37 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4342 ordered_query2547
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1491 (by decide +kernel) )) scalar065_10)

theorem coefficient_0130_2006 :
    rowColumnCheck integerGrams directData pair0130 2006 = true :=
  row_decoded_column integerGrams directData pair0130 pair2006 2006 pair_query2006.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0130 pair2006 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0130 pair2006 1 64 44 48 0 0 0 0 0 pair_query0130.permutations pair_query2006.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0130 pair2006 130 2006 26 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0130 pair_query2006 holo_map026 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 44
    48 64 11 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0111 ordered_query3280 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 48 44 64 17 1 1 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 48 1 17 1 37 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4332 ordered_query3217 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 48 44 1 11 3 17 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4336
    ordered_query2949 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0131_0131 :
    rowColumnCheck integerGrams directData pair0131 131 = true :=
  row_decoded_column integerGrams directData pair0131 pair0131 131 pair_query0131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair0131 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0131 pair0131 1 65 1 65 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0131.permutations
    pair_query0131.permutations (row_hnum_of_cached_queries integerGrams directData pair0131 pair0131 131 131 58 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0131
    pair_query0131 holo_map058 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 65 65 0 0 1 65 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0132 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 65 1 65 58 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0132 ordered_query0132 First066Data.first066_mixed_map058
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 1 65 1 58 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4356 ordered_query4356 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 65 1 1 0 0 65 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4420 ordered_query0068
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4356 (by decide +kernel) )) scalar030_06)

theorem coefficient_0131_1052 :
    rowColumnCheck integerGrams directData pair0131 1052 = true :=
  row_decoded_column integerGrams directData pair0131 pair1052 1052 pair_query1052.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair1052 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0131 pair1052 1 65 17 66 0 0 0 0 0 pair_query0131.permutations pair_query1052.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0131 pair1052 131 1052 58 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0131 pair_query1052 holo_map058 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17
    66 65 2 1 1 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0084 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 66 17 65 56 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0133 ordered_query1204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 17 66 1 56 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4372 ordered_query4423
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 17 1 2 1 29 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4421 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0131_1323 :
    rowColumnCheck integerGrams directData pair0131 1323 = true :=
  row_decoded_column integerGrams directData pair0131 pair1323 1323 pair_query1323.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair1323 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0131
    pair1323 1 65 23 58 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0131.permutations pair_query1323.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0131 pair1323 131 1323 58 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0131 pair_query1323 holo_map058
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 23 58 65 42 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0090 ordered_query3951 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58 23 65 16 1 1 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0125 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 23 58 1 16 1 18 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4378
    ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0731 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 58 23 1 42 2 16 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4413 ordered_query1542 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0131_1365 :
    rowColumnCheck integerGrams directData pair0131 1365 = true :=
  row_decoded_column integerGrams directData pair0131 pair1365 1365 pair_query1365.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair1365 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0131
    pair1365 1 65 24 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0131.permutations pair_query1365.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0131 pair1365 131 1365 58 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0131 pair_query1365 holo_map058
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24 57 65 34 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0091 ordered_query3884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57
    24 65 24 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0124 ordered_query1673 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 24 57 1 24 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query4379 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57
    24 1 34 1 19 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4412 ordered_query1609 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0771 (by decide +kernel) )) scalar030_03)

theorem coefficient_0131_1410 :
    rowColumnCheck integerGrams directData pair0131 1410 = true :=
  row_decoded_column integerGrams directData pair0131 pair1410 1410 pair_query1410.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair1410 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0131 pair1410 1 65 25 60 0 0 0 0 0 pair_query0131.permutations pair_query1410.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0131 pair1410 131 1410 58 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0131 pair_query1410 holo_map058 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 25 60
    65 162 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0092 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 60 25 65 152 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25 60 1 152 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4380 ordered_query4021 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 25 1 162 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4415 ordered_query1676 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0131_1450 :
    rowColumnCheck integerGrams directData pair0131 1450 = true :=
  row_decoded_column integerGrams directData pair0131 pair1450 1450 pair_query1450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair1450 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0131 pair1450 1 65 26 59 0 0 0 0 0 pair_query0131.permutations pair_query1450.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0131 pair1450 131 1450 58 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0131 pair_query1450 holo_map058 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 26 59
    65 170 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0093 ordered_query4018 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 59 26 65 144 2 9 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0258 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26 59 1 144 2 15 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4381 ordered_query3954 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 59 26 1 170 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4414 ordered_query1743 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0131_1645 :
    rowColumnCheck integerGrams directData pair0131 1645 = true :=
  row_decoded_column integerGrams directData pair0131 pair1645 1645 pair_query1645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair1645 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0131 pair1645 1 65 31 64 0 0 0 0 0 pair_query0131.permutations pair_query1645.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0131 pair1645 131 1645 58 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0131 pair_query1645 holo_map058 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31
    64 65 32 1 1 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0098 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 64 31 65 26 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0131 ordered_query2142 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 31 64 1 26 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4386 ordered_query4289
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 31 1 32 1 29 11 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4419 ordered_query2078 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1171 (by decide +kernel) )) scalar065_10)

theorem coefficient_0131_1860 :
    rowColumnCheck integerGrams directData pair0131 1860 = true :=
  row_decoded_column integerGrams directData pair0131 pair1860 1860 pair_query1860.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair1860 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0131 pair1860 1 65 38 55 0 0 0 0 0 pair_query0131.permutations pair_query1860.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0131 pair1860 131 1860 58 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0131 pair_query1860 holo_map058 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    55 65 1 1 1 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0068 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 55 38 65 59 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0122 ordered_query2611 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 38 55 1 59 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4393 ordered_query3686 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 55 38 1 1 1 38 11 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4410 ordered_query2547
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) )) scalar065_10)

theorem coefficient_0131_2028 :
    rowColumnCheck integerGrams directData pair0131 2028 = true :=
  row_decoded_column integerGrams directData pair0131 pair2028 2028 pair_query2028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0131 pair2028 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0131 pair2028 1 65 45 48 0 0 0 0 0 pair_query0131.permutations pair_query2028.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0131 pair2028 131 2028 58 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0131 pair_query2028 holo_map058 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 45
    48 65 43 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0112 ordered_query3281 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 48 45 65 17 1 1 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 48 1 17 1 38 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4400 ordered_query3217 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 48 45 1 43 3 17 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4403
    ordered_query3016 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

theorem coefficient_0132_0132 :
    rowColumnCheck integerGrams directData pair0132 132 = true :=
  row_decoded_column integerGrams directData pair0132 pair0132 132 pair_query0132.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair0132 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0132 pair0132 1 66 1 66 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0132.permutations
    pair_query0132.permutations (row_hnum_of_cached_queries integerGrams directData pair0132 pair0132 132 132 56 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0132
    pair_query0132 holo_map056 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 1 66 66 0 0 1 66 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0068 ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0133 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 1 66 1 66 56 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0133 ordered_query0133 First066Data.first066_mixed_map056
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 1 66 1 56 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query4423 ordered_query4423 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 66 1 1 0 0 66 1 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query4488 ordered_query0068
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4423 (by decide +kernel) )) scalar030_06)

theorem coefficient_0132_1051 :
    rowColumnCheck integerGrams directData pair0132 1051 = true :=
  row_decoded_column integerGrams directData pair0132 pair1051 1051 pair_query1051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair1051 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0132 pair1051 1 66 17 65 0 0 0 0 0 pair_query0132.permutations pair_query1051.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0132 pair1051 132 1051 56 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0132 pair_query1051 holo_map056 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 17
    65 66 2 1 1 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0084 ordered_query4421 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 65 17 66 58 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0132 ordered_query1205 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 17 65 1 58 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4439 ordered_query4356
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 65 17 1 2 1 39 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4487 ordered_query1140 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0132_1372 :
    rowColumnCheck integerGrams directData pair0132 1372 = true :=
  row_decoded_column integerGrams directData pair0132 pair1372 1372 pair_query1372.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair1372 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0132 pair1372 1 66 24 64 0 0 0 0 0 pair_query0132.permutations pair_query1372.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0132 pair1372 132 1372 56 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0132 pair_query1372 holo_map056 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 24
    64 66 34 1 1 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0091 ordered_query4354 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 64 24 66 26 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0131 ordered_query1674 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 24 64 1 26 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4446 ordered_query4289
    First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 64 24 1 34 1 39 11 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4486 ordered_query1609 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0132_1603 :
    rowColumnCheck integerGrams directData pair0132 1603 = true :=
  row_decoded_column integerGrams directData pair0132 pair1603 1603 pair_query1603.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair1603 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0132
    pair1603 1 66 30 58 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0132.permutations pair_query1603.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0132 pair1603 132 1603 56 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0132 pair_query1603 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 30 58 66 40 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0097 ordered_query3952 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 58
    30 66 16 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0125 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 30 58 1 16 1 19 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query4452 ordered_query3887 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0771 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 58 30 1 40 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query4480 ordered_query2011 First066Data.first066_mixed_map040
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) )) scalar030_04)

theorem coefficient_0132_1638 :
    rowColumnCheck integerGrams directData pair0132 1638 = true :=
  row_decoded_column integerGrams directData pair0132 pair1638 1638 pair_query1638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair1638 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0132
    pair1638 1 66 31 57 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0132.permutations pair_query1638.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0132 pair1638 132 1638 56 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0132 pair_query1638 holo_map056
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 31 57 66 32 1 1 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0098 ordered_query3885 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 57
    31 66 24 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0124 ordered_query2143 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 31 57 1 24 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query4453 ordered_query3820 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 57
    31 1 32 1 19 11 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query4479 ordered_query2078 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0771 (by decide +kernel) )) scalar030_03)

theorem coefficient_0132_1676 :
    rowColumnCheck integerGrams directData pair0132 1676 = true :=
  row_decoded_column integerGrams directData pair0132 pair1676 1676 pair_query1676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair1676 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0132 pair1676 1 66 32 60 0 0 0 0 0 pair_query0132.permutations pair_query1676.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0132 pair1676 132 1676 56 3 0 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0132 pair_query1676 holo_map056 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 32 60
    66 160 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0099 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 60 32 66 152 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0127 ordered_query2210 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 32 60 1 152 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4454 ordered_query4021
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 60 32 1 160 2 16 18 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4482 ordered_query2145 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) )) scalar065_10)

theorem coefficient_0132_1709 :
    rowColumnCheck integerGrams directData pair0132 1709 = true :=
  row_decoded_column integerGrams directData pair0132 pair1709 1709 pair_query1709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair1709 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0132 pair1709 1 66 33 59 0 0 0 0 0 pair_query0132.permutations pair_query1709.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0132 pair1709 132 1709 56 3 0 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0132 pair_query1709 holo_map056 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 33 59
    66 168 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0100 ordered_query4019 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0231 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 59 33 66 144 2 9 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0126 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33 59 1 144 2 16 18 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4455 ordered_query3954
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 59 33 1 168 2 16 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4481 ordered_query2212 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) )) scalar065_10)

theorem coefficient_0132_1861 :
    rowColumnCheck integerGrams directData pair0132 1861 = true :=
  row_decoded_column integerGrams directData pair0132 pair1861 1861 pair_query1861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair1861 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0132 pair1861 1 66 38 56 0 0 0 0 0 pair_query0132.permutations pair_query1861.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0132 pair1861 132 1861 56 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0132 pair_query1861 holo_map056 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 38
    56 66 1 1 1 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0105 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 56 38 66 57 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0123 ordered_query2612 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 38 56 1 57 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4460 ordered_query3753
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 56 38 1 1 1 39 11 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4478 ordered_query2547 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0132_2049 :
    rowColumnCheck integerGrams directData pair0132 2049 = true :=
  row_decoded_column integerGrams directData pair0132 pair2049 2049 pair_query2049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0132 pair2049 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0132 pair2049 1 66 46 48 0 0 0 0 0 pair_query0132.permutations pair_query2049.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0132 pair2049 132 2049 56 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0132 pair_query2049 holo_map056 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 1 46
    48 66 41 3 0 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0113 ordered_query3282 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 1 48 46 66 17 1 1 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0115 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 48 1 17 1 39 11 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4468 ordered_query3217
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 48 46 1 41 3 17 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4470 ordered_query3083 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
