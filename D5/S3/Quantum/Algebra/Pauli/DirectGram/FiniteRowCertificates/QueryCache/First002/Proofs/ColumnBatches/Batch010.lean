/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch010.coefficient_0182_0370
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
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

theorem coefficient_0182_0370 :
    rowColumnCheck integerGrams directData pair0182 370 = true :=
  row_decoded_column integerGrams directData pair0182 pair0370 370 pair_query0370.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0370 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0182 pair0370 2 51 5 50 0 0 0 0 0 pair_query0182.permutations pair_query0370.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0182 pair0370 182 370 157 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0370 holo_map157 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5
    50 51 132 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 5 51 25 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 50 2 25 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3422 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 5 2 132 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3467 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0182_0428 :
    rowColumnCheck integerGrams directData pair0182 428 = true :=
  row_decoded_column integerGrams directData pair0182 pair0428 428 pair_query0428.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0428 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0182
    pair0428 2 51 6 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0182.permutations pair_query0428.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0182 pair0428 182 428 157 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0428 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 47 51 4 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0140
    ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 6 51 153 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0181 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 6 47 2 153 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3423 ordered_query3151 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 6 2 4 1 18 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3464 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0182_0489 :
    rowColumnCheck integerGrams directData pair0182 489 = true :=
  row_decoded_column integerGrams directData pair0182 pair0489 489 pair_query0489.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0489 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0182 pair0489 2 51 7 48 0 0 0 0 0 pair_query0182.permutations pair_query0489.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0182 pair0489 182 489 157 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0489 holo_map157 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    48 51 12 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 48 7 51 145 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 48 2 145 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3424 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 7 2 12 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3465 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0182_0668 :
    rowColumnCheck integerGrams directData pair0182 668 = true :=
  row_decoded_column integerGrams directData pair0182 pair0668 668 pair_query0668.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0668 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0182 pair0668 2 51 10 53 0 0 0 0 0 pair_query0182.permutations pair_query0668.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0182 pair0668 182 668 157 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0668 holo_map157 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 53
    51 68 1 2 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 53 10 51 217 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 53 2 217 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3427 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 10 2 68 1 28 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0182_0885 :
    rowColumnCheck integerGrams directData pair0182 885 = true :=
  row_decoded_column integerGrams directData pair0182 pair0885 885 pair_query0885.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0885 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0182 pair0885 2 51 14 52 0 0 0 0 0 pair_query0182.permutations pair_query0885.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0182 pair0885 182 885 157 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0885 holo_map157 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 52
    51 64 1 2 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 52 14 51 221 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 52 2 221 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3431 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 14 2 64 1 38 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0182_1894 :
    rowColumnCheck integerGrams directData pair0182 1894 = true :=
  row_decoded_column integerGrams directData pair0182 pair1894 1894 pair_query1894.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair1894 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0182 pair1894 2 51 39 61 0 0 0 0 0 pair_query0182.permutations pair_query1894.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0182 pair1894 182 1894 157 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0182 pair_query1894 holo_map157 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 61 51 1 1 2 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 39 51 156 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 61 2 156 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3456 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 39 2 1 1 24 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3478 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0182_1945 :
    rowColumnCheck integerGrams directData pair0182 1945 = true :=
  row_decoded_column integerGrams directData pair0182 pair1945 1945 pair_query1945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair1945 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0182 pair1945 2 51 41 59 0 0 0 0 0 pair_query0182.permutations pair_query1945.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0182 pair1945 182 1945 157 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0182 pair_query1945 holo_map157 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    41 59 51 141 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 41 51 16 1 2 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 59 2 16 1 24 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3458 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 59 41 2 141 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3476 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0183_0183 :
    rowColumnCheck integerGrams directData pair0183 183 = true :=
  row_decoded_column integerGrams directData pair0183 pair0183 183 pair_query0183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0183 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0183 pair0183 2 52 2 52 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0183.permutations
    pair_query0183.permutations (row_hnum_of_cached_queries integerGrams directData pair0183 pair0183 183 183 221 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0183
    pair_query0183 holo_map221 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 52 52 0 0 2 52 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0186 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 52 2 52 221 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0186 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 52 2 221 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3486 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    52 2 2 0 0 52 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3536 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3486 (by decide +kernel) )) scalar030_06)

theorem coefficient_0183_0434 :
    rowColumnCheck integerGrams directData pair0183 434 = true :=
  row_decoded_column integerGrams directData pair0183 pair0434 434 pair_query0434.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0434 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0183 pair0434 2 52 6 53 0 0 0 0 0 pair_query0183.permutations pair_query0434.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0183 pair0434 183 434 221 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0434 holo_map221 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    53 52 4 1 2 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 53 6 52 217 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 53 2 217 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3490 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 6 2 4 1 28 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0183_0549 :
    rowColumnCheck integerGrams directData pair0183 549 = true :=
  row_decoded_column integerGrams directData pair0183 pair0549 549 pair_query0549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0549 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0183
    pair0549 2 52 8 49 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0183.permutations pair_query0549.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0183 pair0549 183 549 221 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0549 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 49 52 204 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 8 52 17 1 2 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0183 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 49 2 17 1 15 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3492
    ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 8 2 204 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3533 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0183_0608 :
    rowColumnCheck integerGrams directData pair0183 608 = true :=
  row_decoded_column integerGrams directData pair0183 pair0608 608 pair_query0608.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0608 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0183 pair0608 2 52 9 50 0 0 0 0 0 pair_query0183.permutations pair_query0608.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0183 pair0608 183 608 221 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0608 holo_map221 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9
    50 52 196 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 9 52 25 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 50 2 25 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3493 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 9 2 196 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3534 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0183_0662 :
    rowColumnCheck integerGrams directData pair0183 662 = true :=
  row_decoded_column integerGrams directData pair0183 pair0662 662 pair_query0662.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0662 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0183
    pair0662 2 52 10 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0183.permutations pair_query0662.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0183 pair0662 183 662 221 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0662 holo_map221
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 47 52 68 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0144 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 10 52 153 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0181 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 10 47 2 153 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3494 ordered_query3151 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 10 2 68 1 18 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3531 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0183_0719 :
    rowColumnCheck integerGrams directData pair0183 719 = true :=
  row_decoded_column integerGrams directData pair0183 pair0719 719 pair_query0719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0719 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0183 pair0719 2 52 11 48 0 0 0 0 0 pair_query0183.permutations pair_query0719.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0183 pair0719 183 719 221 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0719 holo_map221 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11
    48 52 76 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 48 11 52 145 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 48 2 145 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3495 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 11 2 76 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3532 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0183_0884 :
    rowColumnCheck integerGrams directData pair0183 884 = true :=
  row_decoded_column integerGrams directData pair0183 pair0884 884 pair_query0884.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair0884 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0183 pair0884 2 52 14 51 0 0 0 0 0 pair_query0183.permutations pair_query0884.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0183 pair0884 183 884 221 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0183 pair_query0884 holo_map221 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14
    51 52 64 1 2 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 51 14 52 157 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 51 2 157 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3498 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 14 2 64 1 28 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0183_1895 :
    rowColumnCheck integerGrams directData pair0183 1895 = true :=
  row_decoded_column integerGrams directData pair0183 pair1895 1895 pair_query1895.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair1895 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0183 pair1895 2 52 39 62 0 0 0 0 0 pair_query0183.permutations pair_query1895.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0183 pair1895 183 1895 221 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0183 pair_query1895 holo_map221 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 62 52 1 1 2 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 39 52 220 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 62 2 220 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3523 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 39 2 1 1 25 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3546 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0183_1970 :
    rowColumnCheck integerGrams directData pair0183 1970 = true :=
  row_decoded_column integerGrams directData pair0183 pair1970 1970 pair_query1970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0183 pair1970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0183 pair1970 2 52 42 59 0 0 0 0 0 pair_query0183.permutations pair_query1970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0183 pair1970 183 1970 221 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0183 pair_query1970 holo_map221 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    42 59 52 205 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 42 52 16 1 2 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 59 2 16 1 25 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3526 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 59 42 2 205 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3543 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0184_0184 :
    rowColumnCheck integerGrams directData pair0184 184 = true :=
  row_decoded_column integerGrams directData pair0184 pair0184 184 pair_query0184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0184 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0184 pair0184 2 53 2 53 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0184.permutations
    pair_query0184.permutations (row_hnum_of_cached_queries integerGrams directData pair0184 pair0184 184 184 217 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0184
    pair_query0184 holo_map217 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 53 53 0 0 2 53 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0187 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 53 2 53 217 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0187 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 53 2 217 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3553 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    53 2 2 0 0 53 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3604 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3553 (by decide +kernel) )) scalar030_06)

theorem coefficient_0184_0433 :
    rowColumnCheck integerGrams directData pair0184 433 = true :=
  row_decoded_column integerGrams directData pair0184 pair0433 433 pair_query0433.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0433 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0184 pair0433 2 53 6 52 0 0 0 0 0 pair_query0184.permutations pair_query0433.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0184 pair0433 184 433 217 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0433 holo_map217 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    52 53 4 1 2 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 52 6 53 221 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 52 2 221 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3557 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 6 2 4 1 38 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0184_0666 :
    rowColumnCheck integerGrams directData pair0184 666 = true :=
  row_decoded_column integerGrams directData pair0184 pair0666 666 pair_query0666.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0666 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0184 pair0666 2 53 10 51 0 0 0 0 0 pair_query0184.permutations pair_query0666.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0184 pair0666 184 666 217 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0666 holo_map217 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10
    51 53 68 1 2 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 51 10 53 157 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 51 2 157 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3561 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 10 2 68 1 38 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0184_0775 :
    rowColumnCheck integerGrams directData pair0184 775 = true :=
  row_decoded_column integerGrams directData pair0184 pair0775 775 pair_query0775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0775 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0184
    pair0775 2 53 12 49 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0184.permutations pair_query0775.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0184 pair0775 184 775 217 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0775 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 49 53 200 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 12 53 17 1 2 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0183 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 12 49 2 17 1 16 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3563
    ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 12 2 200 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3600 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0184_0830 :
    rowColumnCheck integerGrams directData pair0184 830 = true :=
  row_decoded_column integerGrams directData pair0184 pair0830 830 pair_query0830.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0830 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0184 pair0830 2 53 13 50 0 0 0 0 0 pair_query0184.permutations pair_query0830.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0184 pair0830 184 830 217 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0830 holo_map217 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13
    50 53 192 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 13 53 25 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 50 2 25 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3564 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 13 2 192 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3601 ordered_query0873
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0184_0880 :
    rowColumnCheck integerGrams directData pair0184 880 = true :=
  row_decoded_column integerGrams directData pair0184 pair0880 880 pair_query0880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0880 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0184
    pair0880 2 53 14 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0184.permutations pair_query0880.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0184 pair0880 184 880 217 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0880 holo_map217
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 47 53 64 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0148 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 14 53 153 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0181 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 53 14 47 2 153 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3565 ordered_query3151 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 14 2 64 1 18 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3598 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0184_0933 :
    rowColumnCheck integerGrams directData pair0184 933 = true :=
  row_decoded_column integerGrams directData pair0184 pair0933 933 pair_query0933.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair0933 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0184 pair0933 2 53 15 48 0 0 0 0 0 pair_query0184.permutations pair_query0933.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0184 pair0933 184 933 217 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0184 pair_query0933 holo_map217 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 15
    48 53 72 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query3269 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 48 15 53 145 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 48 2 145 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3566 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 48 15 2 72 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3599 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0184_1896 :
    rowColumnCheck integerGrams directData pair0184 1896 = true :=
  row_decoded_column integerGrams directData pair0184 pair1896 1896 pair_query1896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair1896 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0184 pair1896 2 53 39 63 0 0 0 0 0 pair_query0184.permutations pair_query1896.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0184 pair1896 184 1896 217 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0184 pair_query1896 holo_map217 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 63 53 1 1 2 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 39 53 216 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query2666 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 39 63 2 216 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3590 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 63 39 2 1 1 26 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3614 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0184_1994 :
    rowColumnCheck integerGrams directData pair0184 1994 = true :=
  row_decoded_column integerGrams directData pair0184 pair1994 1994 pair_query1994.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0184 pair1994 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0184 pair1994 2 53 43 59 0 0 0 0 0 pair_query0184.permutations pair_query1994.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0184 pair1994 184 1994 217 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0184 pair_query1994 holo_map217 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    43 59 53 201 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query4006 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 43 53 16 1 2 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 43 59 2 16 1 26 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3594 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 59 43 2 201 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3610 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0185_0185 :
    rowColumnCheck integerGrams directData pair0185 185 = true :=
  row_decoded_column integerGrams directData pair0185 pair0185 185 pair_query0185.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair0185 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0185 pair0185 2 54 2 54 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0185.permutations
    pair_query0185.permutations (row_hnum_of_cached_queries integerGrams directData pair0185 pair0185 185 185 155 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0185
    pair_query0185 holo_map155 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 54 54 0 0 2 54 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0188 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 54 2 54 155 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0188 ordered_query0188 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 2 54 2 155 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3620 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    54 2 2 0 0 54 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3672 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3620 (by decide +kernel) )) scalar030_06)

theorem coefficient_0185_0985 :
    rowColumnCheck integerGrams directData pair0185 985 = true :=
  row_decoded_column integerGrams directData pair0185 pair0985 985 pair_query0985.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair0985 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0185
    pair0985 2 54 16 49 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0185.permutations pair_query0985.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0185 pair0985 185 985 155 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0185 pair_query0985 holo_map155
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 49 54 138 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query3337 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 16 54 17 1 2 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0183 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 16 49 2 17 1 17 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3634
    ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 49 16 2 138 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3667 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0185_1036 :
    rowColumnCheck integerGrams directData pair0185 1036 = true :=
  row_decoded_column integerGrams directData pair0185 pair1036 1036 pair_query1036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1036 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0185 pair1036 2 54 17 50 0 0 0 0 0 pair_query0185.permutations pair_query1036.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0185 pair1036 185 1036 155 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1036 holo_map155 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    17 50 54 130 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query3404 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 17 54 25 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 50 2 25 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3635 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 50 17 2 130 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3668 ordered_query1141
    mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0185_1082 :
    rowColumnCheck integerGrams directData pair0185 1082 = true :=
  row_decoded_column integerGrams directData pair0185 pair1082 1082 pair_query1082.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1082 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0185
    pair1082 2 54 18 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0185.permutations pair_query1082.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0185 pair1082 185 1082 155 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1082 holo_map155
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 47 54 2 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0152 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47
    18 54 153 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0181 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 47 2 153 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3636
    ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 47 18 2 2 1 18 12 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3665 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0185_1131 :
    rowColumnCheck integerGrams directData pair0185 1131 = true :=
  row_decoded_column integerGrams directData pair0185 pair1131 1131 pair_query1131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1131 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0185 pair1131 2 54 19 48 0 0 0 0 0 pair_query0185.permutations pair_query1131.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0185 pair1131 185 1131 155 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1131 holo_map155 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 48 54 10 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 48 19 54 145 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 48 2 145 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3637 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 19 2 10 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3666 ordered_query1275 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0185_1406 :
    rowColumnCheck integerGrams directData pair0185 1406 = true :=
  row_decoded_column integerGrams directData pair0185 pair1406 1406 pair_query1406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1406 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0185 pair1406 2 54 25 56 0 0 0 0 0 pair_query0185.permutations pair_query1406.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0185 pair1406 185 1406 155 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1406 holo_map155 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    56 54 34 1 2 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 25 54 185 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query1729 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 25 56 2 185 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3643 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 56 25 2 34 1 28 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3674 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0185_1671 :
    rowColumnCheck integerGrams directData pair0185 1671 = true :=
  row_decoded_column integerGrams directData pair0185 pair1671 1671 pair_query1671.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1671 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0185 pair1671 2 54 32 55 0 0 0 0 0 pair_query0185.permutations pair_query1671.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0185 pair1671 185 1671 155 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1671 holo_map155 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32
    55 54 32 1 2 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 32 54 187 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query2198 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 32 55 2 187 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3650 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 32 2 32 1 38 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3673 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0185_1897 :
    rowColumnCheck integerGrams directData pair0185 1897 = true :=
  row_decoded_column integerGrams directData pair0185 pair1897 1897 pair_query1897.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair1897 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0185 pair1897 2 54 39 64 0 0 0 0 0 pair_query0185.permutations pair_query1897.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0185 pair1897 185 1897 155 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0185 pair_query1897 holo_map155 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 64 54 1 1 2 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 39 54 154 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query2667 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 39 64 2 154 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3657 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 64 39 2 1 1 27 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3682 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0185_2017 :
    rowColumnCheck integerGrams directData pair0185 2017 = true :=
  row_decoded_column integerGrams directData pair0185 pair2017 2017 pair_query2017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0185 pair2017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0185 pair2017 2 54 44 59 0 0 0 0 0 pair_query0185.permutations pair_query2017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0185 pair2017 185 2017 155 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0185 pair_query2017 holo_map155 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    44 59 54 139 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query4007 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 44 54 16 1 2 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 59 2 16 1 27 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3662 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 59 44 2 139 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3677 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0186_0186 :
    rowColumnCheck integerGrams directData pair0186 186 = true :=
  row_decoded_column integerGrams directData pair0186 pair0186 186 pair_query0186.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair0186 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0186 pair0186 2 55 2 55 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0186.permutations
    pair_query0186.permutations (row_hnum_of_cached_queries integerGrams directData pair0186 pair0186 186 186 187 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0186
    pair_query0186 holo_map187 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 55 55 0 0 2 55 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0189 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 55 2 55 187 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0189 ordered_query0189 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 2 55 2 187 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3687 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    55 2 2 0 0 55 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3740 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3687 (by decide +kernel) )) scalar030_06)

theorem coefficient_0186_1091 :
    rowColumnCheck integerGrams directData pair0186 1091 = true :=
  row_decoded_column integerGrams directData pair0186 pair1091 1091 pair_query1091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0186 pair1091 2 55 18 56 0 0 0 0 0 pair_query0186.permutations pair_query1091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0186 pair1091 186 1091 187 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1091 holo_map187 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 56 55 2 1 2 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 18 55 185 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query1261 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 18 56 2 185 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3703 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 18 2 2 1 28 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3741 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0186_1314 :
    rowColumnCheck integerGrams directData pair0186 1314 = true :=
  row_decoded_column integerGrams directData pair0186 pair1314 1314 pair_query1314.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1314 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0186
    pair1314 2 55 23 49 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0186.permutations pair_query1314.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0186 pair1314 186 1314 187 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1314 holo_map187
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 49 55 170 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query3338 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 23 55 17 1 2 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0183 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 23 49 2 17 1 18 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3708
    ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 49 23 2 170 2 15 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3734 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0186_1358 :
    rowColumnCheck integerGrams directData pair0186 1358 = true :=
  row_decoded_column integerGrams directData pair0186 pair1358 1358 pair_query1358.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1358 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0186 pair1358 2 55 24 50 0 0 0 0 0 pair_query0186.permutations pair_query1358.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0186 pair1358 186 1358 187 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1358 holo_map187 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    24 50 55 162 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query3405 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 24 55 25 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 50 2 25 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3709 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 50 24 2 162 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3735 ordered_query1610
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0186_1397 :
    rowColumnCheck integerGrams directData pair0186 1397 = true :=
  row_decoded_column integerGrams directData pair0186 pair1397 1397 pair_query1397.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1397 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0186
    pair1397 2 55 25 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0186.permutations pair_query1397.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0186 pair1397 186 1397 187 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1397 holo_map187
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 47 55 34 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0159 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47
    25 55 153 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0181 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 25 47 2 153 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3710
    ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 25 2 34 1 18 12 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3732 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0186_1439 :
    rowColumnCheck integerGrams directData pair0186 1439 = true :=
  row_decoded_column integerGrams directData pair0186 pair1439 1439 pair_query1439.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1439 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0186 pair1439 2 55 26 48 0 0 0 0 0 pair_query0186.permutations pair_query1439.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0186 pair1439 186 1439 187 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1439 holo_map187 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 48 55 42 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query3271 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 48 26 55 145 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 48 2 145 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3711 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 48 26 2 42 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3733 ordered_query1744 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0186_1670 :
    rowColumnCheck integerGrams directData pair0186 1670 = true :=
  row_decoded_column integerGrams directData pair0186 pair1670 1670 pair_query1670.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1670 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0186 pair1670 2 55 32 54 0 0 0 0 0 pair_query0186.permutations pair_query1670.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0186 pair1670 186 1670 187 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1670 holo_map187 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    32 54 55 32 1 2 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 54 32 55 155 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query2199 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 32 54 2 155 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3717 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 32 2 32 1 28 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3739 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0186_1898 :
    rowColumnCheck integerGrams directData pair0186 1898 = true :=
  row_decoded_column integerGrams directData pair0186 pair1898 1898 pair_query1898.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair1898 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0186 pair1898 2 55 39 65 0 0 0 0 0 pair_query0186.permutations pair_query1898.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0186 pair1898 186 1898 187 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0186 pair_query1898 holo_map187 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 65 55 1 1 2 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 39 55 186 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query2668 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 39 65 2 186 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3724 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 65 39 2 1 1 28 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3750 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0186_2039 :
    rowColumnCheck integerGrams directData pair0186 2039 = true :=
  row_decoded_column integerGrams directData pair0186 pair2039 2039 pair_query2039.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0186 pair2039 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0186 pair2039 2 55 45 59 0 0 0 0 0 pair_query0186.permutations pair_query2039.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0186 pair2039 186 2039 187 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0186 pair_query2039 holo_map187 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    45 59 55 171 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query4008 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 45 55 16 1 2 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 59 2 16 1 28 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3730 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 59 45 2 171 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3744 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0187_0187 :
    rowColumnCheck integerGrams directData pair0187 187 = true :=
  row_decoded_column integerGrams directData pair0187 pair0187 187 pair_query0187.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair0187 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0187 pair0187 2 56 2 56 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0187.permutations
    pair_query0187.permutations (row_hnum_of_cached_queries integerGrams directData pair0187 pair0187 187 187 185 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0187
    pair_query0187 holo_map185 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 56 56 0 0 2 56 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 56 2 56 185 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0190 ordered_query0190 First066Data.first066_mixed_map185
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 2 56 2 185 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3754 ordered_query3754 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 56 2 2 0 0 56 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3808 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3754 (by decide +kernel) )) scalar030_06)

theorem coefficient_0187_1090 :
    rowColumnCheck integerGrams directData pair0187 1090 = true :=
  row_decoded_column integerGrams directData pair0187 pair1090 1090 pair_query1090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0187 pair1090 2 56 18 55 0 0 0 0 0 pair_query0187.permutations pair_query1090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0187 pair1090 187 1090 185 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1090 holo_map185 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 55 56 2 1 2 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 18 56 187 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query1262 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 18 55 2 187 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3770 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 18 2 2 1 38 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3807 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0187_1404 :
    rowColumnCheck integerGrams directData pair0187 1404 = true :=
  row_decoded_column integerGrams directData pair0187 pair1404 1404 pair_query1404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1404 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0187 pair1404 2 56 25 54 0 0 0 0 0 pair_query0187.permutations pair_query1404.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0187 pair1404 187 1404 185 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1404 holo_map185 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    25 54 56 34 1 2 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 54 25 56 155 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query1731 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 25 54 2 155 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3777 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 54 25 2 34 1 38 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3806 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0187_1594 :
    rowColumnCheck integerGrams directData pair0187 1594 = true :=
  row_decoded_column integerGrams directData pair0187 pair1594 1594 pair_query1594.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1594 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0187
    pair1594 2 56 30 49 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0187.permutations pair_query1594.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0187 pair1594 187 1594 185 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1594 holo_map185
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 49 56 168 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query3339 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    30 56 17 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0183 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 30 49 2 17 1 19 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3782 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 49 30 2 168 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3801 ordered_query2012 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) )) scalar030_04)

theorem coefficient_0187_1631 :
    rowColumnCheck integerGrams directData pair0187 1631 = true :=
  row_decoded_column integerGrams directData pair0187 pair1631 1631 pair_query1631.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1631 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0187 pair1631 2 56 31 50 0 0 0 0 0 pair_query0187.permutations pair_query1631.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0187 pair1631 187 1631 185 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1631 holo_map185 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    31 50 56 160 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query3406 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 31 56 25 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 50 2 25 2 16 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3783 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 50 31 2 160 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3802 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0187_1663 :
    rowColumnCheck integerGrams directData pair0187 1663 = true :=
  row_decoded_column integerGrams directData pair0187 pair1663 1663 pair_query1663.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1663 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0187
    pair1663 2 56 32 47 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0187.permutations pair_query1663.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0187 pair1663 187 1663 185 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1663 holo_map185
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 47 56 32 1 2 8 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0166 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47
    32 56 153 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0181 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 32 47 2 153 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3784
    ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 32 2 32 1 18 12 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3799 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0732 (by decide +kernel) )) scalar030_03)

theorem coefficient_0187_1698 :
    rowColumnCheck integerGrams directData pair0187 1698 = true :=
  row_decoded_column integerGrams directData pair0187 pair1698 1698 pair_query1698.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1698 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0187 pair1698 2 56 33 48 0 0 0 0 0 pair_query0187.permutations pair_query1698.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0187 pair1698 187 1698 185 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1698 holo_map185 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 48 56 40 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query3272 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0230 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 48 33 56 145 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 48 2 145 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3785 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 48 33 2 40 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3800 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) )) scalar065_10)

theorem coefficient_0187_1899 :
    rowColumnCheck integerGrams directData pair0187 1899 = true :=
  row_decoded_column integerGrams directData pair0187 pair1899 1899 pair_query1899.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair1899 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0187 pair1899 2 56 39 66 0 0 0 0 0 pair_query0187.permutations pair_query1899.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0187 pair1899 187 1899 185 3 0 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0187 pair_query1899 holo_map185 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 66 56 1 1 2 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query4478 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 39 56 184 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query2669 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 39 66 2 184 3 15 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3791 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 66 39 2 1 1 29 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3818 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0187_2060 :
    rowColumnCheck integerGrams directData pair0187 2060 = true :=
  row_decoded_column integerGrams directData pair0187 pair2060 2060 pair_query2060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0187 pair2060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0187 pair2060 2 56 46 59 0 0 0 0 0 pair_query0187.permutations pair_query2060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0187 pair2060 187 2060 185 3 0 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0187 pair_query2060 holo_map185 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    46 59 56 169 3 0 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query4009 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 46 56 16 1 2 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3138 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 46 59 2 16 1 29 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3798 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 59 46 2 169 3 15 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3811 ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0188_0059 :
    rowColumnCheck integerGrams directData pair0188 59 = true :=
  row_decoded_column integerGrams directData pair0188 pair0059 59 pair_query0059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0059 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0188 pair0059 2 57 0 59 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0188.permutations
    pair_query0059.permutations (row_hnum_of_cached_queries integerGrams directData pair0188 pair0059 188 59 152 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0188
    pair_query0059 holo_map152 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 59 57 136 1 10 19 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    59 0 57 16 1 2 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0193 ordered_query0057 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 59 2 16 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3819 ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 59 0 2 136 1 9 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3878 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0360 (by decide +kernel) )) scalar030_05)

theorem coefficient_0188_0126 :
    rowColumnCheck integerGrams directData pair0188 126 = true :=
  row_decoded_column integerGrams directData pair0188 pair0126 126 pair_query0126.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0126 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0188 pair0126 2 57 1 60 0 0 0 0 0 pair_query0188.permutations pair_query0126.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0188 pair0126 188 126 152 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0126 holo_map152 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    60 57 128 1 20 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0819 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 1 57 24 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 60 2 24 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3820 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 1 2 128 1 9 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3879 ordered_query0069 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0390 (by decide +kernel) )) scalar065_10)

theorem coefficient_0188_0188 :
    rowColumnCheck integerGrams directData pair0188 188 = true :=
  row_decoded_column integerGrams directData pair0188 pair0188 188 pair_query0188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0188 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0188
    pair0188 2 57 2 57 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0188.permutations pair_query0188.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0188 pair0188 188 188 152 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0188 holo_map152 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 57 57 0 0 2 57 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 2 57 152 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0191 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 57 2 152 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3821
    ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 2 2 0 0 57 2 67 1
    1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3876 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3821 (by decide +kernel) )) scalar030_07)

theorem coefficient_0188_0253 :
    rowColumnCheck integerGrams directData pair0188 253 = true :=
  row_decoded_column integerGrams directData pair0188 pair0253 253 pair_query0253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0253 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0188 pair0253 2 57 3 58 0 0 0 0 0 pair_query0188.permutations pair_query0253.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0188 pair0253 188 253 152 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0188 pair_query0253 holo_map152 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    58 57 8 1 20 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0819 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 58 3 57 144 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 58 2 144 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3822 ordered_query3888 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 3 2 8 1 9 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3877
    ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0390 (by decide +kernel) )) scalar065_10)

theorem coefficient_0188_0442 :
    rowColumnCheck integerGrams directData pair0188 442 = true :=
  row_decoded_column integerGrams directData pair0188 pair0442 442 pair_query0442.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0442 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0188 pair0442 2 57 6 61 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0188.permutations
    pair_query0442.permutations (row_hnum_of_cached_queries integerGrams directData pair0188 pair0442 188 442 152 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0188
    pair_query0442 holo_map152 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 61 57 4 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0140 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    61 6 57 156 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0195 ordered_query0459 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 6 61 2 156 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3825
    ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 6 2 4 1 9 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0188_0677 :
    rowColumnCheck integerGrams directData pair0188 677 = true :=
  row_decoded_column integerGrams directData pair0188 pair0677 677 pair_query0677.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0677 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0188 pair0677 2 57 10 62 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0188.permutations
    pair_query0677.permutations (row_hnum_of_cached_queries integerGrams directData pair0188 pair0677 188 677 152 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0188
    pair_query0677 holo_map152 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 62 57 68 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0144 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    62 10 57 220 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0196 ordered_query0727 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 10 62 2 220 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3829
    ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 10 2 68 1 9 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3881 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0188_0896 :
    rowColumnCheck integerGrams directData pair0188 896 = true :=
  row_decoded_column integerGrams directData pair0188 pair0896 896 pair_query0896.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair0896 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0188 pair0896 2 57 14 63 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0188.permutations
    pair_query0896.permutations (row_hnum_of_cached_queries integerGrams directData pair0188 pair0896 188 896 152 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0188
    pair_query0896 holo_map152 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 63 57 64 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0148 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    63 14 57 216 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0197 ordered_query0995 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 14 63 2 216 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3833
    ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 14 2 64 1 9 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3882 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0188_1099 :
    rowColumnCheck integerGrams directData pair0188 1099 = true :=
  row_decoded_column integerGrams directData pair0188 pair1099 1099 pair_query1099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1099 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0188 pair1099 2 57 18 64 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0188.permutations
    pair_query1099.permutations (row_hnum_of_cached_queries integerGrams directData pair0188 pair1099 188 1099 152 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0188
    pair_query1099 holo_map152 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 64 57 2 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0152 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 64 18 57 154 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0198 ordered_query1263 First066Data.first066_mixed_map154
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 18 64 2 154 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3837 ordered_query4290 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 64 18 2 2 1 9 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3883 ordered_query1208 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372 (by decide +kernel) )) scalar063_03)

theorem coefficient_0188_1415 :
    rowColumnCheck integerGrams directData pair0188 1415 = true :=
  row_decoded_column integerGrams directData pair0188 pair1415 1415 pair_query1415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1415 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0188 pair1415 2 57 25 65 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0188.permutations
    pair_query1415.permutations (row_hnum_of_cached_queries integerGrams directData pair0188 pair1415 188 1415 152 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0188
    pair_query1415 holo_map152 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 65 57 34 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0159 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 65 25 57 186 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0199 ordered_query1732 First066Data.first066_mixed_map186
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 25 65 2 186 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3844 ordered_query4357 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 65 25 2 34 1 9 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3884 ordered_query1677 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372 (by decide +kernel) )) scalar063_03)

theorem coefficient_0188_1682 :
    rowColumnCheck integerGrams directData pair0188 1682 = true :=
  row_decoded_column integerGrams directData pair0188 pair1682 1682 pair_query1682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1682 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0188 pair1682 2 57 32 66 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0188.permutations
    pair_query1682.permutations (row_hnum_of_cached_queries integerGrams directData pair0188 pair1682 188 1682 152 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0188
    pair_query1682 holo_map152 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 66 57 32 1 2 19 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0166 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 66 32 57 184 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0200 ordered_query2201 First066Data.first066_mixed_map184
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 32 66 2 184 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3851 ordered_query4424 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 32 2 32 1 9 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3885 ordered_query2146 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0372 (by decide +kernel) )) scalar063_03)

theorem coefficient_0188_1825 :
    rowColumnCheck integerGrams directData pair0188 1825 = true :=
  row_decoded_column integerGrams directData pair0188 pair1825 1825 pair_query1825.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1825 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0188 pair1825 2 57 37 49 0 0 0 0 0 pair_query0188.permutations pair_query1825.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0188 pair1825 188 1825 152 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1825 holo_map152 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    37 49 57 137 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0171 ordered_query3340 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 37 57 17 1 2 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 49 2 17 1 30 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3856 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 49 37 2 137 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3868 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0188_1855 :
    rowColumnCheck integerGrams directData pair0188 1855 = true :=
  row_decoded_column integerGrams directData pair0188 pair1855 1855 pair_query1855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1855 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0188
    pair1855 2 57 38 50 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0188.permutations pair_query1855.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0188 pair1855 188 1855 152 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1855 holo_map152
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38 50 57 129 2 8 21 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0172 ordered_query3407 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 50 38 57 25 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0184 ordered_query2603 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 38 50 2 25 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3857 ordered_query3352
    mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 50 38 2 129 2 24 19 28 1 (-1)
    (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3869 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0188_1880 :
    rowColumnCheck integerGrams directData pair0188 1880 = true :=
  row_decoded_column integerGrams directData pair0188 pair1880 1880 pair_query1880.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1880 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0188 pair1880 2 57 39 47 0 0 0 0 0 pair_query0188.permutations pair_query1880.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0188 pair1880 188 1880 152 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0188 pair_query1880 holo_map152 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 47 57 1 1 2 20 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0100 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 47 39 57 153 2 1 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0181 ordered_query2670 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 39 47 2 153 2 24 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3858 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 39 2 1 1 30 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3866 ordered_query2615
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1212 (by decide +kernel) )) scalar065_10)

theorem coefficient_0188_1908 :
    rowColumnCheck integerGrams directData pair0188 1908 = true :=
  row_decoded_column integerGrams directData pair0188 pair1908 1908 pair_query1908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0188 pair1908 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0188 pair1908 2 57 40 48 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0188.permutations
    pair_query1908.permutations (row_hnum_of_cached_queries integerGrams directData pair0188 pair1908 188 1908 152 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0188
    pair_query1908 holo_map152 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 40 48 57 9 2 8 21 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0174 ordered_query3273 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    48 40 57 145 2 8 21 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0182 ordered_query2737 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 40 48 2 145 2 24 19 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3859 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    48 40 2 9 2 24 19 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3867 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0691 (by decide +kernel) )) scalar056_12)

theorem coefficient_0189_0060 :
    rowColumnCheck integerGrams directData pair0189 60 = true :=
  row_decoded_column integerGrams directData pair0189 pair0060 60 pair_query0060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair0060 2 58 0 60 0 0 0 0 0 pair_query0189.permutations pair_query0060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair0060 189 60 144 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0060 holo_map144 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0
    60 58 136 1 10 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0439 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 0 58 24 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query0058 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 0 60 2 24 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3886 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 60 0 2 136 1 29 0 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3946 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1160 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_0125 :
    rowColumnCheck integerGrams directData pair0189 125 = true :=
  row_decoded_column integerGrams directData pair0189 pair0125 125 pair_query0125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0125 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0189 pair0125 2 58 1 59 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0189.permutations
    pair_query0125.permutations (row_hnum_of_cached_queries integerGrams directData pair0189 pair0125 189 125 144 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0189 pair_query0125 holo_map144 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 59 58 128 1 20 29 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0829 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 1 58 16 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0193 ordered_query0125 First066Data.first066_mixed_map016
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 1 59 2 16 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3887 ordered_query3955 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 59 1 2 128 1 39 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3945 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1590 (by decide +kernel) )) scalar030_02)

theorem coefficient_0189_0189 :
    rowColumnCheck integerGrams directData pair0189 189 = true :=
  row_decoded_column integerGrams directData pair0189 pair0189 189 pair_query0189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0189 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0189 pair0189 2 58 2 58 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0189.permutations
    pair_query0189.permutations (row_hnum_of_cached_queries integerGrams directData pair0189 pair0189 189 189 144 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0189
    pair_query0189 holo_map144 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 58 58 0 0 2 58 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0192 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 58 2 58 144 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0192 ordered_query0192 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2 58 2 144 2 19 19 28 (-1) (-1) 63741653052967504025033587965
    63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query3888 ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 58 58 2 2 0 0 58 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3944 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3888 (by decide +kernel) )) scalar047_03)

theorem coefficient_0189_0252 :
    rowColumnCheck integerGrams directData pair0189 252 = true :=
  row_decoded_column integerGrams directData pair0189 pair0252 252 pair_query0252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0252 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair0252 2 58 3 57 0 0 0 0 0 pair_query0189.permutations pair_query0252.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair0252 189 252 144 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0252 holo_map144 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    57 58 8 1 20 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0809 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 57 3 58 152 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0191 ordered_query0259 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 3 57 2 152 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3889 ordered_query3821 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 3 2 8 1 19 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3943
    ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0790 (by decide +kernel) )) scalar065_10)

theorem coefficient_0189_0502 :
    rowColumnCheck integerGrams directData pair0189 502 = true :=
  row_decoded_column integerGrams directData pair0189 pair0502 502 pair_query0502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0189 pair0502 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0189 pair0502 2 58 7 61 0 0 0 0 0 pair_query0189.permutations pair_query0502.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0189 pair0502 189 502 144 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0189 pair_query0502 holo_map144 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    61 58 12 2 8 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0240 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 61 7 58 156 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query0527 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0004
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 7 61 2 156 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3893 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 61 7 2 12 2 7 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3947 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0215 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
