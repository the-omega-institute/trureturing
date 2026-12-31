/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch008.coefficient_0170_2078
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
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

theorem coefficient_0170_2078 :
    rowColumnCheck integerGrams directData pair0170 2078 = true :=
  row_decoded_column integerGrams directData pair0170 pair2078 2078 pair_query2078.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2078 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2078 2 39 47 57 0 0 0 0 0 pair_query0170.permutations pair_query2078.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2078 170 2078 1 1 2 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2078 holo_map001 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47
    57 39 153 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0181 ordered_query3858 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 57 47 39 152 2 1 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0191 ordered_query3188 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 47 57 2 152 2 25 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2660 ordered_query3821
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0710 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 57 47 2 153 2 21 10 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2670 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2098 :
    rowColumnCheck integerGrams directData pair0170 2098 = true :=
  row_decoded_column integerGrams directData pair0170 pair2098 2098 pair_query2098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2098 2 39 48 58 0 0 0 0 0 pair_query0170.permutations pair_query2098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2098 170 2098 1 1 2 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2098 holo_map001 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48
    58 39 145 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query3925 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 58 48 39 144 2 8 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query3255 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 48 58 2 144 2 26 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2661 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 58 48 2 145 2 22 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2671 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2117 :
    rowColumnCheck integerGrams directData pair0170 2117 = true :=
  row_decoded_column integerGrams directData pair0170 pair2117 2117 pair_query2117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2117 2 39 49 59 0 0 0 0 0 pair_query0170.permutations pair_query2117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2117 170 2117 1 1 2 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2117 holo_map001 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    59 39 17 1 2 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query3992 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 49 39 16 1 2 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3322 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 49 59 2 16 1 32 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2662 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 59 49 2 17 1 22 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2672 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2135 :
    rowColumnCheck integerGrams directData pair0170 2135 = true :=
  row_decoded_column integerGrams directData pair0170 pair2135 2135 pair_query2135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2135 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2135 2 39 50 60 0 0 0 0 0 pair_query0170.permutations pair_query2135.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2135 170 2135 1 1 2 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2135 holo_map001 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 50
    60 39 25 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query4059 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 50 39 24 2 8 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query3389 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 50 60 2 24 2 26 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2663 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0747 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 60 50 2 25 2 22 19 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2673 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2152 :
    rowColumnCheck integerGrams directData pair0170 2152 = true :=
  row_decoded_column integerGrams directData pair0170 pair2152 2152 pair_query2152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2152 2 39 51 61 0 0 0 0 0 pair_query0170.permutations pair_query2152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2152 170 2152 1 1 2 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2152 holo_map001 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 51
    61 39 157 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query4126 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 51 39 156 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query3456 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 51 61 2 156 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2664 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 61 51 2 157 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2674 ordered_query3419
    mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2168 :
    rowColumnCheck integerGrams directData pair0170 2168 = true :=
  row_decoded_column integerGrams directData pair0170 pair2168 2168 pair_query2168.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2168 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2168 2 39 52 62 0 0 0 0 0 pair_query0170.permutations pair_query2168.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2168 170 2168 1 1 2 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2168 holo_map001 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 52
    62 39 221 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query4193 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 52 39 220 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query3523 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 52 62 2 220 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2665 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 62 52 2 221 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2675 ordered_query3486
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2183 :
    rowColumnCheck integerGrams directData pair0170 2183 = true :=
  row_decoded_column integerGrams directData pair0170 pair2183 2183 pair_query2183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2183 2 39 53 63 0 0 0 0 0 pair_query0170.permutations pair_query2183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2183 170 2183 1 1 2 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2183 holo_map001 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 53
    63 39 217 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query4260 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 53 39 216 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query3590 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 53 63 2 216 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2666 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 63 53 2 217 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2676 ordered_query3553
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2197 :
    rowColumnCheck integerGrams directData pair0170 2197 = true :=
  row_decoded_column integerGrams directData pair0170 pair2197 2197 pair_query2197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2197 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2197 2 39 54 64 0 0 0 0 0 pair_query0170.permutations pair_query2197.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2197 170 2197 1 1 2 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2197 holo_map001 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 54
    64 39 155 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query4327 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 54 39 154 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query3657 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 54 64 2 154 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2667 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 64 54 2 155 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2677 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2210 :
    rowColumnCheck integerGrams directData pair0170 2210 = true :=
  row_decoded_column integerGrams directData pair0170 pair2210 2210 pair_query2210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2210 2 39 55 65 0 0 0 0 0 pair_query0170.permutations pair_query2210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2210 170 2210 1 1 2 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2210 holo_map001 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 55
    65 39 187 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query4394 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 55 39 186 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query3724 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 55 65 2 186 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2668 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 65 55 2 187 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2678 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0170_2222 :
    rowColumnCheck integerGrams directData pair0170 2222 = true :=
  row_decoded_column integerGrams directData pair0170 pair2222 2222 pair_query2222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2222 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0170 pair2222 2 39 56 66 0 0 0 0 0 pair_query0170.permutations pair_query2222.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0170 pair2222 170 2222 1 1 2 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2222 holo_map001 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 56
    66 39 185 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query4461 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 56 39 184 3 0 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query3791 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 56 66 2 184 3 16 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2669 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 66 56 2 185 3 14 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2679 ordered_query3754 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_0038 :
    rowColumnCheck integerGrams directData pair0171 38 = true :=
  row_decoded_column integerGrams directData pair0171 pair0038 38 pair_query0038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0038 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair0038 2 40 0 38 0 0 0 0 0 pair_query0171.permutations pair_query0038.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair0038 171 38 9 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0038 holo_map009 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 38 40
    136 1 10 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query2586 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0427 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 38 0 40 129 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0224
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 0 38 2 129 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2680 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 38 0 2 136 1 37 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2718 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1480 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_0103 :
    rowColumnCheck integerGrams directData pair0171 103 = true :=
  row_decoded_column integerGrams directData pair0171 pair0103 103 pair_query0103.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0103 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair0103 2 40 1 37 0 0 0 0 0 pair_query0171.permutations pair_query0103.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair0103 171 103 9 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0103 holo_map009 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 37
    40 128 1 20 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query2519 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0807 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 37 1 40 137 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0171 ordered_query0107 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 1 37 2 137 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2681 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 37 1 2 128 1 17 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2717 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0710 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_0171 :
    rowColumnCheck integerGrams directData pair0171 171 = true :=
  row_decoded_column integerGrams directData pair0171 pair0171 171 pair_query0171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0171 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0171 pair0171 2 40 2 40 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0171.permutations
    pair_query0171.permutations (row_hnum_of_cached_queries integerGrams directData pair0171 pair0171 171 171 9 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0171
    pair_query0171 holo_map009 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 40 40 0 0 2 40 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0174 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 40 2 40 9 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0174 ordered_query0174 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 2 40 2 9 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query2682 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    40 2 2 0 0 40 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2720 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2682 (by decide +kernel) )) scalar047_03)

theorem coefficient_0171_0234 :
    rowColumnCheck integerGrams directData pair0171 234 = true :=
  row_decoded_column integerGrams directData pair0171 pair0234 234 pair_query0234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0234 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0171 pair0234 2 40 3 39 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0171.permutations
    pair_query0234.permutations (row_hnum_of_cached_queries integerGrams directData pair0171 pair0234 171 234 9 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0171
    pair_query0234 holo_map009 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 39 40 8 1 20 27 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query2653 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0827 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 3 40 1 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0173 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 39 2 1 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query2683 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 39 3 2 8 1 37 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2719 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1510 (by decide +kernel) )) scalar030_02)

theorem coefficient_0171_0361 :
    rowColumnCheck integerGrams directData pair0171 361 = true :=
  row_decoded_column integerGrams directData pair0171 pair0361 361 pair_query0361.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0361 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair0361 2 40 5 41 0 0 0 0 0 pair_query0171.permutations pair_query0361.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair0361 171 361 9 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0361 holo_map009 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 41
    40 132 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query2787 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 41 5 40 141 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query0375 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 5 41 2 141 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2685 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 41 5 2 132 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2721 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_0600 :
    rowColumnCheck integerGrams directData pair0171 600 = true :=
  row_decoded_column integerGrams directData pair0171 pair0600 600 pair_query0600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0600 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair0600 2 40 9 42 0 0 0 0 0 pair_query0171.permutations pair_query0600.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair0600 171 600 9 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0600 holo_map009 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 42
    40 196 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 42 9 40 205 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query0643 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 9 42 2 205 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2689 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 9 2 196 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2722 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_0823 :
    rowColumnCheck integerGrams directData pair0171 823 = true :=
  row_decoded_column integerGrams directData pair0171 pair0823 823 pair_query0823.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0823 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair0823 2 40 13 43 0 0 0 0 0 pair_query0171.permutations pair_query0823.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair0823 171 823 9 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0823 holo_map009 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13 43
    40 192 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 43 13 40 201 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query0911 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 13 43 2 201 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2693 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43 13 2 192 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2723 ordered_query0873 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_1030 :
    rowColumnCheck integerGrams directData pair0171 1030 = true :=
  row_decoded_column integerGrams directData pair0171 pair1030 1030 pair_query1030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair1030 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair1030 2 40 17 44 0 0 0 0 0 pair_query0171.permutations pair_query1030.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair1030 171 1030 9 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query1030 holo_map009 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17 44
    40 130 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 44 17 40 139 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query1179 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 17 44 2 139 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2697 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44 17 2 130 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2724 ordered_query1141 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_1353 :
    rowColumnCheck integerGrams directData pair0171 1353 = true :=
  row_decoded_column integerGrams directData pair0171 pair1353 1353 pair_query1353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair1353 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair1353 2 40 24 45 0 0 0 0 0 pair_query0171.permutations pair_query1353.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair1353 171 1353 9 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query1353 holo_map009 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24 45
    40 162 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 45 24 40 171 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query1648 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 24 45 2 171 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2704 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45 24 2 162 2 5 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2725 ordered_query1610 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_1627 :
    rowColumnCheck integerGrams directData pair0171 1627 = true :=
  row_decoded_column integerGrams directData pair0171 pair1627 1627 pair_query1627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair1627 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair1627 2 40 31 46 0 0 0 0 0 pair_query0171.permutations pair_query1627.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair1627 171 1627 9 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query1627 holo_map009 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31 46
    40 160 2 8 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query3122 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0238 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 46 31 40 169 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query2117 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 31 46 2 169 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2711 ordered_query3084
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 46 31 2 160 2 5 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2726 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0159 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_2079 :
    rowColumnCheck integerGrams directData pair0171 2079 = true :=
  row_decoded_column integerGrams directData pair0171 pair2079 2079 pair_query2079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair2079 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171
    pair2079 2 40 47 58 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0171.permutations pair_query2079.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0171 pair2079 171 2079 9 2 8 10 14 1 1 (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0171 pair_query2079 holo_map009
    holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 58 40 153 2 1 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
    ordered_query0181 ordered_query3926 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58 47 40 144 2 8 20 28
    (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0192 ordered_query3189 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 47 58 2 144 2 25 19 28 (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query2727
    ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0719 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 58 47 2 153 2 23 10
    28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2738 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654
    (by decide +kernel) )) scalar047_01)

theorem coefficient_0171_2097 :
    rowColumnCheck integerGrams directData pair0171 2097 = true :=
  row_decoded_column integerGrams directData pair0171 pair2097 2097 pair_query2097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair2097 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0171 pair2097 2 40 48 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0171.permutations
    pair_query2097.permutations (row_hnum_of_cached_queries integerGrams directData pair0171 pair2097 171 2097 9 2 8 11 14 1 1 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0171
    pair_query2097 holo_map009 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 48 57 40 145 2 8 24 28 (-1) (-1) (-34243527198477718498674462165)
    (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0182 ordered_query3859 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 57 48 40 152 2 1 22 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0191 ordered_query3256
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 48 57 2 152 2 27 10 28 1 1
    (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2728 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0766 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 57 48 2 145 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
    ordered_query2737 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0171_2118 :
    rowColumnCheck integerGrams directData pair0171 2118 = true :=
  row_decoded_column integerGrams directData pair0171 pair2118 2118 pair_query2118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair2118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair2118 2 40 49 60 0 0 0 0 0 pair_query0171.permutations pair_query2118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair2118 171 2118 9 2 8 12 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query2118 holo_map009 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    60 40 17 1 2 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 49 40 24 2 8 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query3323 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 49 60 2 24 2 27 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2729 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0775 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 49 2 17 1 23 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2740 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0171_2134 :
    rowColumnCheck integerGrams directData pair0171 2134 = true :=
  row_decoded_column integerGrams directData pair0171 pair2134 2134 pair_query2134.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair2134 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0171 pair2134 2 40 50 59 0 0 0 0 0 pair_query0171.permutations pair_query2134.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0171 pair2134 171 2134 9 2 8 13 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0171 pair_query2134 holo_map009 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 50
    59 40 25 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query3993 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 50 40 16 1 2 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 59 2 16 1 33 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2730 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 59 50 2 25 2 23 19 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2739 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0172_0172 :
    rowColumnCheck integerGrams directData pair0172 172 = true :=
  row_decoded_column integerGrams directData pair0172 pair0172 172 pair_query0172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0172 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0172 pair0172 2 41 2 41 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0172.permutations
    pair_query0172.permutations (row_hnum_of_cached_queries integerGrams directData pair0172 pair0172 172 172 141 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0172
    pair_query0172 holo_map141 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 41 41 0 0 2 41 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0175 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 41 2 41 141 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0175 ordered_query0175 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 2 41 2 141 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2749 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    41 2 2 0 0 41 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2788 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2749 (by decide +kernel) )) scalar030_06)

theorem coefficient_0172_0297 :
    rowColumnCheck integerGrams directData pair0172 297 = true :=
  row_decoded_column integerGrams directData pair0172 pair0297 297 pair_query0297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0297 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0172
    pair0297 2 41 4 39 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0172.permutations pair_query0297.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0172 pair0297 172 297 141 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0297 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 39 41 140 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query2654 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 4 41 1 1 2 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0173 ordered_query0309 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 4 39 2 1 1 14 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2751
    ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 39 4 2 140 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2786 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0172_0360 :
    rowColumnCheck integerGrams directData pair0172 360 = true :=
  row_decoded_column integerGrams directData pair0172 pair0360 360 pair_query0360.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0360 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0172 pair0360 2 41 5 40 0 0 0 0 0 pair_query0172.permutations pair_query0360.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0172 pair0360 172 360 141 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0360 holo_map141 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5
    40 41 132 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query2721 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 40 5 41 9 2 8 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query0376 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 5 40 2 9 2 11 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2752 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 40 5 2 132 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2787 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0172_0418 :
    rowColumnCheck integerGrams directData pair0172 418 = true :=
  row_decoded_column integerGrams directData pair0172 pair0418 418 pair_query0418.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0418 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0172
    pair0418 2 41 6 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0172.permutations pair_query0418.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0172 pair0418 172 418 141 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0418 holo_map141
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 37 41 4 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0140
    ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 6 41 137 2 1 2 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0171 ordered_query0443 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0030 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 41 6 37 2 137 2 11 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2753 ordered_query2481 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 6 2 4 1 17 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2784 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0172_0479 :
    rowColumnCheck integerGrams directData pair0172 479 = true :=
  row_decoded_column integerGrams directData pair0172 pair0479 479 pair_query0479.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0479 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0172 pair0479 2 41 7 38 0 0 0 0 0 pair_query0172.permutations pair_query0479.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0172 pair0479 172 479 141 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0479 holo_map141 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    38 41 12 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query2587 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 38 7 41 129 2 8 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query0510 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0226
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 7 38 2 129 2 11 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2754 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0327 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 38 7 2 12 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2785 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0172_0658 :
    rowColumnCheck integerGrams directData pair0172 658 = true :=
  row_decoded_column integerGrams directData pair0172 pair0658 658 pair_query0658.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0658 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0172 pair0658 2 41 10 43 0 0 0 0 0 pair_query0172.permutations pair_query0658.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0172 pair0658 172 658 141 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0658 holo_map141 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 43
    41 68 1 2 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 43 10 41 201 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query0711 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 10 43 2 201 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2757 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 10 2 68 1 27 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0172_0875 :
    rowColumnCheck integerGrams directData pair0172 875 = true :=
  row_decoded_column integerGrams directData pair0172 pair0875 875 pair_query0875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0875 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0172 pair0875 2 41 14 42 0 0 0 0 0 pair_query0172.permutations pair_query0875.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0172 pair0875 172 875 141 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0875 holo_map141 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 42
    41 64 1 2 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 42 14 41 205 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query0979 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 14 42 2 205 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2761 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 42 14 2 64 1 37 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2789 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0172_2119 :
    rowColumnCheck integerGrams directData pair0172 2119 = true :=
  row_decoded_column integerGrams directData pair0172 pair2119 2119 pair_query2119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair2119 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0172 pair2119 2 41 49 61 0 0 0 0 0 pair_query0172.permutations pair_query2119.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0172 pair2119 172 2119 141 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0172 pair_query2119 holo_map141 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    61 41 17 1 2 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query4128 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0114 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 49 41 156 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query3324 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 49 61 2 156 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2796 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 61 49 2 17 1 24 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2808 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0972 (by decide +kernel) )) scalar065_10)

theorem coefficient_0172_2150 :
    rowColumnCheck integerGrams directData pair0172 2150 = true :=
  row_decoded_column integerGrams directData pair0172 pair2150 2150 pair_query2150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair2150 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0172 pair2150 2 41 51 59 0 0 0 0 0 pair_query0172.permutations pair_query2150.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0172 pair2150 172 2150 141 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0172 pair_query2150 holo_map141 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 51
    59 41 157 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query3994 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 51 41 16 1 2 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3458 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 51 59 2 16 1 34 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2798 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 59 51 2 157 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2806 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0173_0173 :
    rowColumnCheck integerGrams directData pair0173 173 = true :=
  row_decoded_column integerGrams directData pair0173 pair0173 173 pair_query0173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0173 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0173 pair0173 2 42 2 42 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0173.permutations
    pair_query0173.permutations (row_hnum_of_cached_queries integerGrams directData pair0173 pair0173 173 173 205 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0173
    pair_query0173 holo_map205 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 42 42 0 0 2 42 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0176 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 42 2 42 205 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0176 ordered_query0176 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 2 42 2 205 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2816 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    42 2 2 0 0 42 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2856 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2816 (by decide +kernel) )) scalar030_06)

theorem coefficient_0173_0424 :
    rowColumnCheck integerGrams directData pair0173 424 = true :=
  row_decoded_column integerGrams directData pair0173 pair0424 424 pair_query0424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0173 pair0424 2 42 6 43 0 0 0 0 0 pair_query0173.permutations pair_query0424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0173 pair0424 173 424 205 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0424 holo_map205 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    43 42 4 1 2 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 43 6 42 201 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query0444 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0006
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 6 43 2 201 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2820 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 6 2 4 1 27 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2857 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0173_0539 :
    rowColumnCheck integerGrams directData pair0173 539 = true :=
  row_decoded_column integerGrams directData pair0173 pair0539 539 pair_query0539.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0539 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0173
    pair0539 2 42 8 39 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0173.permutations pair_query0539.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0173 pair0539 173 539 205 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0539 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 39 42 204 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 8 42 1 1 2 5 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0173 ordered_query0578 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 8 39 2 1 1 15 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2822
    ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 8 2 204 2 14 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2853 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0173_0598 :
    rowColumnCheck integerGrams directData pair0173 598 = true :=
  row_decoded_column integerGrams directData pair0173 pair0598 598 pair_query0598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0598 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0173 pair0598 2 42 9 40 0 0 0 0 0 pair_query0173.permutations pair_query0598.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0173 pair0598 173 598 205 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0598 holo_map205 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9
    40 42 196 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 40 9 42 9 2 8 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query0645 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 9 40 2 9 2 12 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2823 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 9 2 196 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2854 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0173_0652 :
    rowColumnCheck integerGrams directData pair0173 652 = true :=
  row_decoded_column integerGrams directData pair0173 pair0652 652 pair_query0652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0652 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0173
    pair0652 2 42 10 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0173.permutations pair_query0652.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0173 pair0652 173 652 205 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0652 holo_map205
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 37 42 68 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0144 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 10 42 137 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0171 ordered_query0712 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 42 10 37 2 137 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2824 ordered_query2481 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 10 2 68 1 17 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2851 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0173_0709 :
    rowColumnCheck integerGrams directData pair0173 709 = true :=
  row_decoded_column integerGrams directData pair0173 pair0709 709 pair_query0709.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0709 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0173 pair0709 2 42 11 38 0 0 0 0 0 pair_query0173.permutations pair_query0709.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0173 pair0709 173 709 205 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0709 holo_map205 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 11
    38 42 76 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 38 11 42 129 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query0779 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0227
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 11 38 2 129 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2825 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 11 2 76 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2852 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0173_0874 :
    rowColumnCheck integerGrams directData pair0173 874 = true :=
  row_decoded_column integerGrams directData pair0173 pair0874 874 pair_query0874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0874 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0173 pair0874 2 42 14 41 0 0 0 0 0 pair_query0173.permutations pair_query0874.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0173 pair0874 173 874 205 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0874 holo_map205 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14
    41 42 64 1 2 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0148 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 41 14 42 141 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query0980 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 14 41 2 141 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2828 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 41 14 2 64 1 27 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2855 ordered_query0940 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0173_2120 :
    rowColumnCheck integerGrams directData pair0173 2120 = true :=
  row_decoded_column integerGrams directData pair0173 pair2120 2120 pair_query2120.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair2120 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0173 pair2120 2 42 49 62 0 0 0 0 0 pair_query0173.permutations pair_query2120.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0173 pair2120 173 2120 205 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0173 pair_query2120 holo_map205 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    62 42 17 1 2 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query4196 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 49 42 220 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query3325 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 49 62 2 220 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2863 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 62 49 2 17 1 25 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2876 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0173_2165 :
    rowColumnCheck integerGrams directData pair0173 2165 = true :=
  row_decoded_column integerGrams directData pair0173 pair2165 2165 pair_query2165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair2165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0173 pair2165 2 42 52 59 0 0 0 0 0 pair_query0173.permutations pair_query2165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0173 pair2165 173 2165 205 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0173 pair_query2165 holo_map205 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 52
    59 42 221 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query3995 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 52 42 16 1 2 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 52 59 2 16 1 35 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2866 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 59 52 2 221 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2873 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0174_0174 :
    rowColumnCheck integerGrams directData pair0174 174 = true :=
  row_decoded_column integerGrams directData pair0174 pair0174 174 pair_query0174.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0174 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0174 pair0174 2 43 2 43 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0174.permutations
    pair_query0174.permutations (row_hnum_of_cached_queries integerGrams directData pair0174 pair0174 174 174 201 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0174
    pair_query0174 holo_map201 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 43 43 0 0 2 43 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0177 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 43 2 43 201 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0177 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 2 43 2 201 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2883 ordered_query2883 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    43 2 2 0 0 43 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2924 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2883 (by decide +kernel) )) scalar030_06)

theorem coefficient_0174_0423 :
    rowColumnCheck integerGrams directData pair0174 423 = true :=
  row_decoded_column integerGrams directData pair0174 pair0423 423 pair_query0423.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0423 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0174 pair0423 2 43 6 42 0 0 0 0 0 pair_query0174.permutations pair_query0423.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0174 pair0423 174 423 201 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0423 holo_map201 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6
    42 43 4 1 2 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0140 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 42 6 43 205 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query0445 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0005
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 42 2 205 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2887 ordered_query2816 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 6 2 4 1 37 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2923 ordered_query0404 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0174_0656 :
    rowColumnCheck integerGrams directData pair0174 656 = true :=
  row_decoded_column integerGrams directData pair0174 pair0656 656 pair_query0656.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0656 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0174 pair0656 2 43 10 41 0 0 0 0 0 pair_query0174.permutations pair_query0656.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0174 pair0656 174 656 201 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0656 holo_map201 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10
    41 43 68 1 2 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0144 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 41 10 43 141 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 41 2 141 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2891 ordered_query2749 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 10 2 68 1 37 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query0672 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0174_0765 :
    rowColumnCheck integerGrams directData pair0174 765 = true :=
  row_decoded_column integerGrams directData pair0174 pair0765 765 pair_query0765.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0765 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0174
    pair0765 2 43 12 39 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0174.permutations pair_query0765.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0174 pair0765 174 765 201 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0765 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 39 43 200 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 12 43 1 1 2 6 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0173 ordered_query0847 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 12 39 2 1 1 16 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2893
    ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0652 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 12 2 200 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2920 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0174_0820 :
    rowColumnCheck integerGrams directData pair0174 820 = true :=
  row_decoded_column integerGrams directData pair0174 pair0820 820 pair_query0820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0820 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0174 pair0820 2 43 13 40 0 0 0 0 0 pair_query0174.permutations pair_query0820.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0174 pair0820 174 820 201 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0820 holo_map201 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13
    40 43 192 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 40 13 43 9 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 40 2 9 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2894 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 13 2 192 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2921 ordered_query0873
    mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0174_0870 :
    rowColumnCheck integerGrams directData pair0174 870 = true :=
  row_decoded_column integerGrams directData pair0174 pair0870 870 pair_query0870.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0870 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0174
    pair0870 2 43 14 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0174.permutations pair_query0870.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0174 pair0870 174 870 201 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0870 holo_map201
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 37 43 64 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0148 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 14 43 137 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0171 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 14 37 2 137 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2895 ordered_query2481 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 14 2 64 1 17 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2918 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0174_0923 :
    rowColumnCheck integerGrams directData pair0174 923 = true :=
  row_decoded_column integerGrams directData pair0174 pair0923 923 pair_query0923.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0923 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0174 pair0923 2 43 15 38 0 0 0 0 0 pair_query0174.permutations pair_query0923.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0174 pair0923 174 923 201 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0923 holo_map201 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 15
    38 43 72 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 38 15 43 129 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0228
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 15 38 2 129 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2896 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 15 2 72 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2919 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0174_2121 :
    rowColumnCheck integerGrams directData pair0174 2121 = true :=
  row_decoded_column integerGrams directData pair0174 pair2121 2121 pair_query2121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair2121 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0174 pair2121 2 43 49 63 0 0 0 0 0 pair_query0174.permutations pair_query2121.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0174 pair2121 174 2121 201 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0174 pair_query2121 holo_map201 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    63 43 17 1 2 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0116 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 49 43 216 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query3326 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 49 63 2 216 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2930 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 63 49 2 17 1 26 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2944 ordered_query3285
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1052 (by decide +kernel) )) scalar065_10)

theorem coefficient_0174_2179 :
    rowColumnCheck integerGrams directData pair0174 2179 = true :=
  row_decoded_column integerGrams directData pair0174 pair2179 2179 pair_query2179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair2179 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0174 pair2179 2 43 53 59 0 0 0 0 0 pair_query0174.permutations pair_query2179.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0174 pair2179 174 2179 201 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0174 pair_query2179 holo_map201 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 53
    59 43 217 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 53 43 16 1 2 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 59 2 16 1 36 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2934 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1452 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 59 53 2 217 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2940 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0175_0175 :
    rowColumnCheck integerGrams directData pair0175 175 = true :=
  row_decoded_column integerGrams directData pair0175 pair0175 175 pair_query0175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair0175 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0175 pair0175 2 44 2 44 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0175.permutations
    pair_query0175.permutations (row_hnum_of_cached_queries integerGrams directData pair0175 pair0175 175 175 139 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0175
    pair_query0175 holo_map139 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 44 44 0 0 2 44 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0178 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 44 2 44 139 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0178 ordered_query0178 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 2 44 2 139 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query2950 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    44 2 2 0 0 44 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2992 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2950 (by decide +kernel) )) scalar030_06)

theorem coefficient_0175_0975 :
    rowColumnCheck integerGrams directData pair0175 975 = true :=
  row_decoded_column integerGrams directData pair0175 pair0975 975 pair_query0975.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair0975 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0175
    pair0975 2 44 16 39 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0175.permutations pair_query0975.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0175 pair0975 175 975 139 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0175 pair_query0975 holo_map139
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 39 44 138 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query2657 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 16 44 1 1 2 7 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0173 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 16 39 2 1 1 17 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2964
    ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 39 16 2 138 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2987 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0175_1026 :
    rowColumnCheck integerGrams directData pair0175 1026 = true :=
  row_decoded_column integerGrams directData pair0175 pair1026 1026 pair_query1026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0175 pair1026 2 44 17 40 0 0 0 0 0 pair_query0175.permutations pair_query1026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0175 pair1026 175 1026 139 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1026 holo_map139 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    17 40 44 130 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query2724 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 40 17 44 9 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query1183 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 17 40 2 9 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2965 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 40 17 2 130 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2988 ordered_query1141
    mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0175_1072 :
    rowColumnCheck integerGrams directData pair0175 1072 = true :=
  row_decoded_column integerGrams directData pair0175 pair1072 1072 pair_query1072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1072 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0175
    pair1072 2 44 18 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0175.permutations pair_query1072.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0175 pair1072 175 1072 139 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1072 holo_map139
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 37 44 2 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0152 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37
    18 44 137 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0171 ordered_query1250 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 18 37 2 137 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2966
    ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 18 2 2 1 17 12 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query2985 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0175_1121 :
    rowColumnCheck integerGrams directData pair0175 1121 = true :=
  row_decoded_column integerGrams directData pair0175 pair1121 1121 pair_query1121.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1121 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0175 pair1121 2 44 19 38 0 0 0 0 0 pair_query0175.permutations pair_query1121.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0175 pair1121 175 1121 139 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1121 holo_map139 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 38 44 10 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query2590 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 38 19 44 129 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query1317 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0229 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 19 38 2 129 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2967 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 38 19 2 10 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2986 ordered_query1275 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0175_1396 :
    rowColumnCheck integerGrams directData pair0175 1396 = true :=
  row_decoded_column integerGrams directData pair0175 pair1396 1396 pair_query1396.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1396 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0175 pair1396 2 44 25 46 0 0 0 0 0 pair_query0175.permutations pair_query1396.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0175 pair1396 175 1396 139 3 0 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1396 holo_map139 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25
    46 44 34 1 2 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 46 25 44 169 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query1719 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 25 46 2 169 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2973 ordered_query3084
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 25 2 34 1 27 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2994 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0175_1661 :
    rowColumnCheck integerGrams directData pair0175 1661 = true :=
  row_decoded_column integerGrams directData pair0175 pair1661 1661 pair_query1661.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1661 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0175 pair1661 2 44 32 45 0 0 0 0 0 pair_query0175.permutations pair_query1661.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0175 pair1661 175 1661 139 3 0 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1661 holo_map139 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32
    45 44 32 1 2 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 45 32 44 171 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query2188 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 32 45 2 171 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2980 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 32 2 32 1 37 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0175_2122 :
    rowColumnCheck integerGrams directData pair0175 2122 = true :=
  row_decoded_column integerGrams directData pair0175 pair2122 2122 pair_query2122.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair2122 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0175 pair2122 2 44 49 64 0 0 0 0 0 pair_query0175.permutations pair_query2122.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0175 pair2122 175 2122 139 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0175 pair_query2122 holo_map139 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    64 44 17 1 2 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 49 44 154 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query3327 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 49 64 2 154 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2997 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 64 49 2 17 1 27 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3012 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0175_2192 :
    rowColumnCheck integerGrams directData pair0175 2192 = true :=
  row_decoded_column integerGrams directData pair0175 pair2192 2192 pair_query2192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair2192 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0175 pair2192 2 44 54 59 0 0 0 0 0 pair_query0175.permutations pair_query2192.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0175 pair2192 175 2192 139 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0175 pair_query2192 holo_map139 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 54
    59 44 155 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query3997 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 54 44 16 1 2 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 59 2 16 1 37 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3002 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 59 54 2 155 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3007 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0176_0176 :
    rowColumnCheck integerGrams directData pair0176 176 = true :=
  row_decoded_column integerGrams directData pair0176 pair0176 176 pair_query0176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair0176 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0176 pair0176 2 45 2 45 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0176.permutations
    pair_query0176.permutations (row_hnum_of_cached_queries integerGrams directData pair0176 pair0176 176 176 171 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0176
    pair_query0176 holo_map171 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 45 45 0 0 2 45 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0179 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 45 2 45 171 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0179 ordered_query0179 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 2 45 2 171 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3017 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    45 2 2 0 0 45 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3060 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3017 (by decide +kernel) )) scalar030_06)

theorem coefficient_0176_1081 :
    rowColumnCheck integerGrams directData pair0176 1081 = true :=
  row_decoded_column integerGrams directData pair0176 pair1081 1081 pair_query1081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1081 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0176 pair1081 2 45 18 46 0 0 0 0 0 pair_query0176.permutations pair_query1081.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0176 pair1081 176 1081 171 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1081 holo_map171 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 46 45 2 1 2 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 46 18 45 169 3 0 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query1251 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 18 46 2 169 3 12 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3033 ordered_query3084
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 18 2 2 1 27 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3061 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0176_1304 :
    rowColumnCheck integerGrams directData pair0176 1304 = true :=
  row_decoded_column integerGrams directData pair0176 pair1304 1304 pair_query1304.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1304 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0176
    pair1304 2 45 23 39 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0176.permutations pair_query1304.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0176 pair1304 176 1304 171 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1304 holo_map171
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 39 45 170 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query2658 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39 23 45 1 1 2 8 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0173 ordered_query1586 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 23 39 2 1 1 18 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3038
    ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 39 23 2 170 2 14 10
    28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3054 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0176_1348 :
    rowColumnCheck integerGrams directData pair0176 1348 = true :=
  row_decoded_column integerGrams directData pair0176 pair1348 1348 pair_query1348.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1348 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0176 pair1348 2 45 24 40 0 0 0 0 0 pair_query0176.permutations pair_query1348.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0176 pair1348 176 1348 171 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1348 holo_map171 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    24 40 45 162 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query2725 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 40 24 45 9 2 8 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query1653 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 24 40 2 9 2 15 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3039 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 40 24 2 162 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3055 ordered_query1610
    mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0176_1387 :
    rowColumnCheck integerGrams directData pair0176 1387 = true :=
  row_decoded_column integerGrams directData pair0176 pair1387 1387 pair_query1387.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1387 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0176
    pair1387 2 45 25 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0176.permutations pair_query1387.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0176 pair1387 176 1387 171 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1387 holo_map171
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 37 45 34 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0159 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37
    25 45 137 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0171 ordered_query1720 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 25 37 2 137 2 15 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3040
    ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 25 2 34 1 17 12 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3052 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0176_1429 :
    rowColumnCheck integerGrams directData pair0176 1429 = true :=
  row_decoded_column integerGrams directData pair0176 pair1429 1429 pair_query1429.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1429 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0176 pair1429 2 45 26 38 0 0 0 0 0 pair_query0176.permutations pair_query1429.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0176 pair1429 176 1429 171 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1429 holo_map171 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 38 45 42 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query2591 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 38 26 45 129 2 8 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query1787 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 26 38 2 129 2 15 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3041 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 38 26 2 42 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3053 ordered_query1744 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0176_1660 :
    rowColumnCheck integerGrams directData pair0176 1660 = true :=
  row_decoded_column integerGrams directData pair0176 pair1660 1660 pair_query1660.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1660 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0176 pair1660 2 45 32 44 0 0 0 0 0 pair_query0176.permutations pair_query1660.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0176 pair1660 176 1660 171 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1660 holo_map171 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    32 44 45 32 1 2 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0166 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0117 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 44 32 45 139 3 0 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query2189 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 32 44 2 139 3 12 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3047 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 32 2 32 1 27 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3059 ordered_query2146
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0176_2123 :
    rowColumnCheck integerGrams directData pair0176 2123 = true :=
  row_decoded_column integerGrams directData pair0176 pair2123 2123 pair_query2123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair2123 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0176 pair2123 2 45 49 65 0 0 0 0 0 pair_query0176.permutations pair_query2123.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0176 pair2123 176 2123 171 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0176 pair_query2123 holo_map171 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    65 45 17 1 2 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query4400 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0118 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 49 45 186 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query3328 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 49 65 2 186 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3064 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 65 49 2 17 1 28 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3080 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0176_2204 :
    rowColumnCheck integerGrams directData pair0176 2204 = true :=
  row_decoded_column integerGrams directData pair0176 pair2204 2204 pair_query2204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair2204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0176 pair2204 2 45 55 59 0 0 0 0 0 pair_query0176.permutations pair_query2204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0176 pair2204 176 2204 171 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0176 pair_query2204 holo_map171 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 55
    59 45 187 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query3998 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 55 45 16 1 2 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 55 59 2 16 1 38 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3070 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1532 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 59 55 2 187 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3074 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0177_0177 :
    rowColumnCheck integerGrams directData pair0177 177 = true :=
  row_decoded_column integerGrams directData pair0177 pair0177 177 pair_query0177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair0177 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0177 pair0177 2 46 2 46 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0177.permutations
    pair_query0177.permutations (row_hnum_of_cached_queries integerGrams directData pair0177 pair0177 177 177 169 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0177
    pair_query0177 holo_map169 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 46 46 0 0 2 46 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0180 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 46 2 46 169 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0180 ordered_query0180 First066Data.first066_mixed_map169
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 2 46 2 169 3 11 11 18 1 1 64675141289472036797976301800
    64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query3084 ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 46 2 2 0 0 46 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3128 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3084 (by decide +kernel) )) scalar030_06)

theorem coefficient_0177_1080 :
    rowColumnCheck integerGrams directData pair0177 1080 = true :=
  row_decoded_column integerGrams directData pair0177 pair1080 1080 pair_query1080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0177 pair1080 2 46 18 45 0 0 0 0 0 pair_query0177.permutations pair_query1080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0177 pair1080 177 1080 169 3 0 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1080 holo_map169 holo_dim3 holo_nums3 entry_holo3_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    18 45 46 2 1 2 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0152 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 45 18 46 171 3 0 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query1252 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 18 45 2 171 3 13 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3100 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 18 2 2 1 37 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3127 ordered_query1208
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

theorem coefficient_0177_1394 :
    rowColumnCheck integerGrams directData pair0177 1394 = true :=
  row_decoded_column integerGrams directData pair0177 pair1394 1394 pair_query1394.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1394 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0177 pair1394 2 46 25 44 0 0 0 0 0 pair_query0177.permutations pair_query1394.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0177 pair1394 177 1394 169 3 0 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1394 holo_map169 holo_dim3 holo_nums3 entry_holo3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    25 44 46 34 1 2 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0159 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0107 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 44 25 46 139 3 0 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query1721 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 25 44 2 139 3 13 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3107 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 44 25 2 34 1 37 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3126 ordered_query1677
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1492 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
