/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch009.coefficient_0177_1584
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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

theorem coefficient_0177_1584 :
    rowColumnCheck integerGrams directData pair0177 1584 = true :=
  row_decoded_column integerGrams directData pair0177 pair1584 1584 pair_query1584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1584 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0177
    pair1584 2 46 30 39 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0177.permutations pair_query1584.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0177 pair1584 177 1584 169 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1584 holo_map169
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 39 46 168 2 1 5 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query2659 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 39
    30 46 1 1 2 9 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0173 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 30 39 2 1 1 19 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950)
    IntegerQuarticData.mixed1 ordered_query3112 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0772 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 39 30 2 168 2 14 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3121 ordered_query2012 First066Data.first066_mixed_map168
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0402 (by decide +kernel) )) scalar030_04)

theorem coefficient_0177_1621 :
    rowColumnCheck integerGrams directData pair0177 1621 = true :=
  row_decoded_column integerGrams directData pair0177 pair1621 1621 pair_query1621.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1621 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0177 pair1621 2 46 31 40 0 0 0 0 0 pair_query0177.permutations pair_query1621.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0177 pair1621 177 1621 169 3 0 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1621 holo_map169 holo_dim3 holo_nums3 entry_holo3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    31 40 46 160 2 8 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query2726 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 40 31 46 9 2 8 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query2123 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 31 40 2 9 2 16 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3113 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 40 31 2 160 2 14 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3122 ordered_query2079
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0177_1653 :
    rowColumnCheck integerGrams directData pair0177 1653 = true :=
  row_decoded_column integerGrams directData pair0177 pair1653 1653 pair_query1653.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1653 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0177
    pair1653 2 46 32 37 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0177.permutations pair_query1653.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0177 pair1653 177 1653 169 3 0 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1653 holo_map169
    holo_dim3 holo_nums3 entry_holo3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 37 46 32 1 2 7 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0166 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37
    32 46 137 2 1 7 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0171 ordered_query2190 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 32 37 2 137 2 16 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3114
    ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 32 2 32 1 17 12 40 1 1
    (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3119 ordered_query2146 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0692 (by decide +kernel) )) scalar030_03)

theorem coefficient_0177_1688 :
    rowColumnCheck integerGrams directData pair0177 1688 = true :=
  row_decoded_column integerGrams directData pair0177 pair1688 1688 pair_query1688.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1688 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0177 pair1688 2 46 33 38 0 0 0 0 0 pair_query0177.permutations pair_query1688.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0177 pair1688 177 1688 169 3 0 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1688 holo_map169 holo_dim3 holo_nums3 entry_holo3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 38 46 40 2 8 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query2592 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 38 33 46 129 2 8 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query2257 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0231 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 33 38 2 129 2 16 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3115 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 38 33 2 40 2 14 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3120 ordered_query2213
    First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0411 (by decide +kernel) )) scalar065_10)

theorem coefficient_0177_2124 :
    rowColumnCheck integerGrams directData pair0177 2124 = true :=
  row_decoded_column integerGrams directData pair0177 pair2124 2124 pair_query2124.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair2124 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0177 pair2124 2 46 49 66 0 0 0 0 0 pair_query0177.permutations pair_query2124.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0177 pair2124 177 2124 169 3 0 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0177 pair_query2124 holo_map169 holo_dim3 holo_nums3 entry_holo3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49
    66 46 17 1 2 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0183 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0119 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 49 46 184 3 0 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query3329 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 49 66 2 184 3 17 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3131 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66 49 2 17 1 29 12 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3148 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1172 (by decide +kernel) )) scalar065_10)

theorem coefficient_0177_2215 :
    rowColumnCheck integerGrams directData pair0177 2215 = true :=
  row_decoded_column integerGrams directData pair0177 pair2215 2215 pair_query2215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair2215 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0177 pair2215 2 46 56 59 0 0 0 0 0 pair_query0177.permutations pair_query2215.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0177 pair2215 177 2215 169 3 0 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0177 pair_query2215 holo_map169 holo_dim3 holo_nums3 entry_holo3_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 56
    59 46 185 3 0 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query3999 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0016 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 56 46 16 1 2 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 59 2 16 1 39 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3138 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 59 56 2 185 3 15 11 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3141 ordered_query3754 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0281 (by decide +kernel) )) scalar065_10)

theorem coefficient_0178_0049 :
    rowColumnCheck integerGrams directData pair0178 49 = true :=
  row_decoded_column integerGrams directData pair0178 pair0049 49 pair_query0049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0049 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0178 pair0049 2 47 0 49 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0178.permutations
    pair_query0049.permutations (row_hnum_of_cached_queries integerGrams directData pair0178 pair0049 178 49 153 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0178
    pair_query0049 holo_map153 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 49 47 136 1 10 18 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    49 0 47 17 1 2 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0183 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 49 2 17 1 10 12 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0412 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 49 0 2 136 1 8 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query3198 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0320 (by decide +kernel) )) scalar030_05)

theorem coefficient_0178_0116 :
    rowColumnCheck integerGrams directData pair0178 116 = true :=
  row_decoded_column integerGrams directData pair0178 pair0116 116 pair_query0116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0178 pair0116 2 47 1 50 0 0 0 0 0 pair_query0178.permutations pair_query0116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0178 pair0116 178 116 153 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0116 holo_map153 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1
    50 47 128 1 20 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0818 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 1 47 25 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 50 2 25 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3150 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 50 1 2 128 1 8 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3199 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0350 (by decide +kernel) )) scalar065_10)

theorem coefficient_0178_0178 :
    rowColumnCheck integerGrams directData pair0178 178 = true :=
  row_decoded_column integerGrams directData pair0178 pair0178 178 pair_query0178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0178 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0178
    pair0178 2 47 2 47 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0178.permutations pair_query0178.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0178 pair0178 178 178 153 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0178 holo_map153 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 47 47 0 0 2 47 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0136
    ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 47 2 47 153 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0181 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0029
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 47 2 153 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query3151 ordered_query3151
    mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 2 2 0 0 47 2 67 1 1 47205546730511225992418442960
    47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query3196 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3151 (by decide +kernel) ))
    scalar030_07)

theorem coefficient_0178_0243 :
    rowColumnCheck integerGrams directData pair0178 243 = true :=
  row_decoded_column integerGrams directData pair0178 pair0243 243 pair_query0243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0243 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0178 pair0243 2 47 3 48 0 0 0 0 0 pair_query0178.permutations pair_query0243.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0178 pair0243 178 243 153 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0243 holo_map153 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    48 47 8 1 20 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0818 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 48 3 47 145 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0225
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 48 2 145 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3152 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 48 3 2 8 1 8 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0350 (by decide +kernel) )) scalar065_10)

theorem coefficient_0178_0432 :
    rowColumnCheck integerGrams directData pair0178 432 = true :=
  row_decoded_column integerGrams directData pair0178 pair0432 432 pair_query0432.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0432 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0178 pair0432 2 47 6 51 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0178.permutations
    pair_query0432.permutations (row_hnum_of_cached_queries integerGrams directData pair0178 pair0432 178 432 153 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0178
    pair_query0432 holo_map153 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 6 51 47 4 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0140 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    51 6 47 157 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0185 ordered_query0449 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 6 51 2 157 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3155
    ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 6 2 4 1 8 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3200 ordered_query0404 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0332
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0178_0667 :
    rowColumnCheck integerGrams directData pair0178 667 = true :=
  row_decoded_column integerGrams directData pair0178 pair0667 667 pair_query0667.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0667 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0178 pair0667 2 47 10 52 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0178.permutations
    pair_query0667.permutations (row_hnum_of_cached_queries integerGrams directData pair0178 pair0667 178 667 153 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0178
    pair_query0667 holo_map153 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 10 52 47 68 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0144 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    52 10 47 221 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0186 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10 52 2 221 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3159
    ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 10 2 68 1 8 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3201 ordered_query0672 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0332
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0178_0886 :
    rowColumnCheck integerGrams directData pair0178 886 = true :=
  row_decoded_column integerGrams directData pair0178 pair0886 886 pair_query0886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0886 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0178 pair0886 2 47 14 53 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0178.permutations
    pair_query0886.permutations (row_hnum_of_cached_queries integerGrams directData pair0178 pair0886 178 886 153 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0178
    pair_query0886 holo_map153 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 14 53 47 64 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0148 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    53 14 47 217 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0187 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14 53 2 217 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3163
    ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 14 2 64 1 8 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3202 ordered_query0940 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0332
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0178_1089 :
    rowColumnCheck integerGrams directData pair0178 1089 = true :=
  row_decoded_column integerGrams directData pair0178 pair1089 1089 pair_query1089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1089 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0178 pair1089 2 47 18 54 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0178.permutations
    pair_query1089.permutations (row_hnum_of_cached_queries integerGrams directData pair0178 pair1089 178 1089 153 2 1 5 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0178
    pair_query1089 holo_map153 holo_dim2 holo_nums2 entry_holo2_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 18 54 47 2 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0152 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 54 18 47 155 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0188 ordered_query1253 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 18 54 2 155 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3167 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    54 18 2 2 1 8 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3203 ordered_query1208 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0332 (by decide +kernel) )) scalar063_03)

theorem coefficient_0178_1405 :
    rowColumnCheck integerGrams directData pair0178 1405 = true :=
  row_decoded_column integerGrams directData pair0178 pair1405 1405 pair_query1405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1405 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0178 pair1405 2 47 25 55 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0178.permutations
    pair_query1405.permutations (row_hnum_of_cached_queries integerGrams directData pair0178 pair1405 178 1405 153 2 1 6 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0178
    pair_query1405 holo_map153 holo_dim2 holo_nums2 entry_holo2_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 25 55 47 34 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0159 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 55 25 47 187 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0189 ordered_query1722 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 25 55 2 187 3 7 11 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3174 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    55 25 2 34 1 8 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3204 ordered_query1677 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0332 (by decide +kernel) )) scalar063_03)

theorem coefficient_0178_1672 :
    rowColumnCheck integerGrams directData pair0178 1672 = true :=
  row_decoded_column integerGrams directData pair0178 pair1672 1672 pair_query1672.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1672 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0178 pair1672 2 47 32 56 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0178.permutations
    pair_query1672.permutations (row_hnum_of_cached_queries integerGrams directData pair0178 pair1672 178 1672 153 2 1 7 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0178
    pair_query1672 holo_map153 holo_dim2 holo_nums2 entry_holo2_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 32 56 47 32 1 2 18 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0166 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0098 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 56 32 47 185 3 0 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0190 ordered_query2191 First066Data.first066_mixed_map185
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 32 56 2 185 3 7 11 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3181 ordered_query3754 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 56 32 2 32 1 8 12 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3205 ordered_query2146 First066Data.first066_mixed_map032
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0332 (by decide +kernel) )) scalar063_03)

theorem coefficient_0178_1835 :
    rowColumnCheck integerGrams directData pair0178 1835 = true :=
  row_decoded_column integerGrams directData pair0178 pair1835 1835 pair_query1835.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1835 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0178 pair1835 2 47 37 59 0 0 0 0 0 pair_query0178.permutations pair_query1835.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0178 pair1835 178 1835 153 2 1 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1835 holo_map153 holo_dim2 holo_nums2 entry_holo2_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    37 59 47 137 2 1 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0171 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 37 47 16 1 2 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 59 2 16 1 20 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3186 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 59 37 2 137 2 20 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3208 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) )) scalar065_10)

theorem coefficient_0178_1865 :
    rowColumnCheck integerGrams directData pair0178 1865 = true :=
  row_decoded_column integerGrams directData pair0178 pair1865 1865 pair_query1865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1865 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0178 pair1865 2 47 38 60 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query0178.permutations
    pair_query1865.permutations (row_hnum_of_cached_queries integerGrams directData pair0178 pair1865 178 1865 153 2 1 12 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query0178
    pair_query1865 holo_map153 holo_dim2 holo_nums2 entry_holo2_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38 60 47 129 2 8 25 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query0172 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 38 47 24 2 8 25 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query0194 ordered_query2593 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 38 60 2 24 2 20 19 28 (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3187 ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 60 38 2 129 2 20 19 28 1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3209 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) )) scalar056_12)

theorem coefficient_0178_1890 :
    rowColumnCheck integerGrams directData pair0178 1890 = true :=
  row_decoded_column integerGrams directData pair0178 pair1890 1890 pair_query1890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1890 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0178 pair1890 2 47 39 57 0 0 0 0 0 pair_query0178.permutations pair_query1890.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0178 pair1890 178 1890 153 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1890 holo_map153 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 57 47 1 1 2 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0110 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 57 39 47 152 2 1 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0191 ordered_query2660 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 39 57 2 152 2 20 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query3821
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0570 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 39 2 1 1 20 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0812 (by decide +kernel) )) scalar065_10)

theorem coefficient_0178_1918 :
    rowColumnCheck integerGrams directData pair0178 1918 = true :=
  row_decoded_column integerGrams directData pair0178 pair1918 1918 pair_query1918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1918 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0178
    pair1918 2 47 40 58 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0178.permutations pair_query1918.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0178 pair1918 178 1918 153 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1918 holo_map153
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 40 58 47 9 2 8 25 28 1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0174 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 58 40 47 144 2 8 25 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0192 ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0249 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 40 58 2 144 2 20 19 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3189
    ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 58 40 2 9 2 20 19 28
    1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query3207 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0579
    (by decide +kernel) )) scalar056_00)

theorem coefficient_0179_0050 :
    rowColumnCheck integerGrams directData pair0179 50 = true :=
  row_decoded_column integerGrams directData pair0179 pair0050 50 pair_query0050.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0050 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair0050 2 48 0 50 0 0 0 0 0 pair_query0179.permutations pair_query0050.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair0050 179 50 145 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0050 holo_map145 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0
    50 48 136 1 10 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query3398 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0438 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 50 0 48 25 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0184 ordered_query0048 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 0 50 2 25 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3216 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 50 0 2 136 1 28 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3266 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_0115 :
    rowColumnCheck integerGrams directData pair0179 115 = true :=
  row_decoded_column integerGrams directData pair0179 pair0115 115 pair_query0115.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0115 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0179 pair0115 2 48 1 49 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0179.permutations
    pair_query0115.permutations (row_hnum_of_cached_queries integerGrams directData pair0179 pair0115 179 115 145 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0179 pair_query0115 holo_map145 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 49 48 128 1 20 28 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0135 ordered_query3331 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0828 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 49 1 48 17 1 2 1 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0183 ordered_query0115 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 49 2 17 1 11 12 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query3217 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0452 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 48 49 1 2 128 1 38 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3265 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1550 (by decide +kernel) )) scalar030_02)

theorem coefficient_0179_0179 :
    rowColumnCheck integerGrams directData pair0179 179 = true :=
  row_decoded_column integerGrams directData pair0179 pair0179 179 pair_query0179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0179 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0179 pair0179 2 48 2 48 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0179.permutations
    pair_query0179.permutations (row_hnum_of_cached_queries integerGrams directData pair0179 pair0179 179 179 145 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0179
    pair_query0179 holo_map145 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 48 48 0 0 2 48 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0182 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 48 2 48 145 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0182 ordered_query0182 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 2 48 2 145 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3218 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    48 2 2 0 0 48 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3264 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3218 (by decide +kernel) )) scalar047_03)

theorem coefficient_0179_0242 :
    rowColumnCheck integerGrams directData pair0179 242 = true :=
  row_decoded_column integerGrams directData pair0179 pair0242 242 pair_query0242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0242 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair0242 2 48 3 47 0 0 0 0 0 pair_query0179.permutations pair_query0242.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair0242 179 242 145 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0242 holo_map145 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3
    47 48 8 1 20 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0137 ordered_query3197 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0808 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 47 3 48 153 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0181 ordered_query0249 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 3 47 2 153 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3219 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 47 3 2 8 1 18 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3263 ordered_query0203 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0750 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_0492 :
    rowColumnCheck integerGrams directData pair0179 492 = true :=
  row_decoded_column integerGrams directData pair0179 pair0492 492 pair_query0492.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0492 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair0492 2 48 7 51 0 0 0 0 0 pair_query0179.permutations pair_query0492.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair0492 179 492 145 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0492 holo_map145 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 7
    51 48 12 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0141 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 51 7 48 157 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query0517 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0004
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 7 51 2 157 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3223 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 7 2 12 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3267 ordered_query0471 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_0723 :
    rowColumnCheck integerGrams directData pair0179 723 = true :=
  row_decoded_column integerGrams directData pair0179 pair0723 723 pair_query0723.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0723 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair0723 2 48 11 52 0 0 0 0 0 pair_query0179.permutations pair_query0723.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair0723 179 723 145 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0723 holo_map145 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    11 52 48 76 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0145 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 52 11 48 221 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query0785 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 11 52 2 221 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3227 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 11 2 76 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3268 ordered_query0739 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_0938 :
    rowColumnCheck integerGrams directData pair0179 938 = true :=
  row_decoded_column integerGrams directData pair0179 pair0938 938 pair_query0938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0938 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair0938 2 48 15 53 0 0 0 0 0 pair_query0179.permutations pair_query0938.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair0938 179 938 145 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0938 holo_map145 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    15 53 48 72 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0149 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 53 15 48 217 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 15 53 2 217 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3231 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 53 15 2 72 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3269 ordered_query1007 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_1137 :
    rowColumnCheck integerGrams directData pair0179 1137 = true :=
  row_decoded_column integerGrams directData pair0179 pair1137 1137 pair_query1137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1137 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair1137 2 48 19 54 0 0 0 0 0 pair_query0179.permutations pair_query1137.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair1137 179 1137 145 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1137 holo_map145 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    19 54 48 10 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0153 ordered_query3666 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 54 19 48 155 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query1321 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 19 54 2 155 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3235 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 54 19 2 10 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3270 ordered_query1275 mixed_map010
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_1446 :
    rowColumnCheck integerGrams directData pair0179 1446 = true :=
  row_decoded_column integerGrams directData pair0179 pair1446 1446 pair_query1446.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1446 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair1446 2 48 26 55 0 0 0 0 0 pair_query0179.permutations pair_query1446.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair1446 179 1446 145 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1446 holo_map145 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    26 55 48 42 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0160 ordered_query3733 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 26 48 187 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query1790 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 26 55 2 187 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3242 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 55 26 2 42 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3271 ordered_query1744 mixed_map042
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_1706 :
    rowColumnCheck integerGrams directData pair0179 1706 = true :=
  row_decoded_column integerGrams directData pair0179 pair1706 1706 pair_query1706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1706 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair1706 2 48 33 56 0 0 0 0 0 pair_query0179.permutations pair_query1706.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair1706 179 1706 145 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1706 holo_map145 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    33 56 48 40 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0167 ordered_query3800 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 33 48 185 3 0 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query2259 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 33 56 2 185 3 9 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3249 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 56 33 2 40 2 6 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3272 ordered_query2213 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_1836 :
    rowColumnCheck integerGrams directData pair0179 1836 = true :=
  row_decoded_column integerGrams directData pair0179 pair1836 1836 pair_query1836.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1836 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179
    pair1836 2 48 37 60 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0179.permutations pair_query1836.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0179 pair1836 179 1836 145 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1836
    holo_map145 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 60 48 137 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0171 ordered_query4068 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    60 37 48 24 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0194 ordered_query2527 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 37 60 2 24 2 21 19 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query3253 ordered_query4022 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 60 37 2 137 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3276 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_01)

theorem coefficient_0179_1864 :
    rowColumnCheck integerGrams directData pair0179 1864 = true :=
  row_decoded_column integerGrams directData pair0179 pair1864 1864 pair_query1864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1864 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair1864 2 48 38 59 0 0 0 0 0 pair_query0179.permutations pair_query1864.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair1864 179 1864 145 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1864 holo_map145 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    38 59 48 129 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query4001 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 38 48 16 1 2 31 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query2594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 59 2 16 1 21 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3254 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 59 38 2 129 2 23 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3275 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_1891 :
    rowColumnCheck integerGrams directData pair0179 1891 = true :=
  row_decoded_column integerGrams directData pair0179 pair1891 1891 pair_query1891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1891 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0179 pair1891 2 48 39 58 0 0 0 0 0 pair_query0179.permutations pair_query1891.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0179 pair1891 179 1891 145 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0179 pair_query1891 holo_map145 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 58 48 1 1 2 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0111 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 58 39 48 144 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query2661 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 39 58 2 144 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3255 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 39 2 1 1 21 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3274 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0852 (by decide +kernel) )) scalar065_10)

theorem coefficient_0179_1917 :
    rowColumnCheck integerGrams directData pair0179 1917 = true :=
  row_decoded_column integerGrams directData pair0179 pair1917 1917 pair_query1917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair1917 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0179 pair1917 2 48 40 57 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0179.permutations
    pair_query1917.permutations (row_hnum_of_cached_queries integerGrams directData pair0179 pair1917 179 1917 145 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0179
    pair_query1917 holo_map145 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 40 57 48 9 2 8 24 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0174 ordered_query3867 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    57 40 48 152 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0191 ordered_query2728 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 40 57 2 152 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query3256 ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 57 40 2 9 2 21 19 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query3273 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0180_0047 :
    rowColumnCheck integerGrams directData pair0180 47 = true :=
  row_decoded_column integerGrams directData pair0180 pair0047 47 pair_query0047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0047 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0180 pair0047 2 49 0 47 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0180.permutations
    pair_query0047.permutations (row_hnum_of_cached_queries integerGrams directData pair0180 pair0047 180 47 17 1 2 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0180
    pair_query0047 holo_map017 holo_dim1 holo_nums1 entry_holo1_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 47 49 136 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0134 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    47 0 49 153 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0181 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 47 2 153 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3283
    ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 0 2 136 1 18 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3330 ordered_query0002 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0180_0114 :
    rowColumnCheck integerGrams directData pair0180 114 = true :=
  row_decoded_column integerGrams directData pair0180 pair0114 114 pair_query0114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0114 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0180 pair0114 2 49 1 48 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0180.permutations
    pair_query0114.permutations (row_hnum_of_cached_queries integerGrams directData pair0180 pair0114 180 114 17 1 2 1 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0180
    pair_query0114 holo_map017 holo_dim1 holo_nums1 entry_holo1_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 48 49 128 1 20 38 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0135 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0838 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 48 1 49 145 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0182 ordered_query0116 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 1 48 2 145 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3284 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 48 1 2 128 1 28 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3331 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1150 (by decide +kernel) )) scalar057_01)

theorem coefficient_0180_0180 :
    rowColumnCheck integerGrams directData pair0180 180 = true :=
  row_decoded_column integerGrams directData pair0180 pair0180 180 pair_query0180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0180 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0180 pair0180 2 49 2 49 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0180.permutations
    pair_query0180.permutations (row_hnum_of_cached_queries integerGrams directData pair0180 pair0180 180 180 17 1 2 2 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0180
    pair_query0180 holo_map017 holo_dim1 holo_nums1 entry_holo1_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 49 49 0 0 2 49 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0183 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 49 2 49 17 1 2 2 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0183 ordered_query0183 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 49 2 17 1 12 12 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3285 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0492 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 49 2 2 0 0 49 2 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3332 ordered_query0136
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3285 (by decide +kernel) )) scalar057_06)

theorem coefficient_0180_0245 :
    rowColumnCheck integerGrams directData pair0180 245 = true :=
  row_decoded_column integerGrams directData pair0180 pair0245 245 pair_query0245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0245 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0180 pair0245 2 49 3 50 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0180.permutations
    pair_query0245.permutations (row_hnum_of_cached_queries integerGrams directData pair0180 pair0245 180 245 17 1 2 3 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0180
    pair_query0245 holo_map017 holo_dim1 holo_nums1 entry_holo1_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 50 49 8 1 20 38 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0838 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    50 3 49 25 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0184 ordered_query0250 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 3 50 2 25 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3286
    ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 3 2 8 1 28 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3333 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1150
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0180_0309 :
    rowColumnCheck integerGrams directData pair0180 309 = true :=
  row_decoded_column integerGrams directData pair0180 pair0309 309 pair_query0309.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0309 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180
    pair0309 2 49 4 51 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0180.permutations pair_query0309.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0180 pair0309 180 309 17 1 2 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0309 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 51 49 140 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 51 4 49 157 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0185 ordered_query0317 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 4 51 2 157 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3287 ordered_query3419 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 4 2 140 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3334 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0180_0552 :
    rowColumnCheck integerGrams directData pair0180 552 = true :=
  row_decoded_column integerGrams directData pair0180 pair0552 552 pair_query0552.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0552 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180
    pair0552 2 49 8 52 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0180.permutations pair_query0552.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0180 pair0552 180 552 17 1 2 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0552 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 8 52 49 204 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0142 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 52 8 49 221 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0186 ordered_query0585 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 8 52 2 221 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3291 ordered_query3486 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 8 2 204 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3335 ordered_query0538 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0180_0779 :
    rowColumnCheck integerGrams directData pair0180 779 = true :=
  row_decoded_column integerGrams directData pair0180 pair0779 779 pair_query0779.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0779 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180
    pair0779 2 49 12 53 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0180.permutations pair_query0779.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0180 pair0779 180 779 17 1 2 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0779 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 12 53 49 200 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0146 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 53 12 49 217 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0187 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 12 53 2 217 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3295 ordered_query3553 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53 12 2 200 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3336 ordered_query0806 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0180_0990 :
    rowColumnCheck integerGrams directData pair0180 990 = true :=
  row_decoded_column integerGrams directData pair0180 pair0990 990 pair_query0990.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair0990 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180
    pair0990 2 49 16 54 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0180.permutations pair_query0990.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0180 pair0990 180 990 17 1 2 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0180 pair_query0990 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 16 54 49 138 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0150 ordered_query3667 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 54 16 49 155 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0188 ordered_query1121 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 16 54 2 155 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3299 ordered_query3620 mixed_map155
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 54 16 2 138 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3337 ordered_query1074 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0180_1320 :
    rowColumnCheck integerGrams directData pair0180 1320 = true :=
  row_decoded_column integerGrams directData pair0180 pair1320 1320 pair_query1320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1320 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180
    pair1320 2 49 23 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0180.permutations pair_query1320.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0180 pair1320 180 1320 17 1 2 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1320 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 23 55 49 170 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0157 ordered_query3734 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 55 23 49 187 3 0 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0189 ordered_query1590 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 23 55 2 187 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3306 ordered_query3687 mixed_map187
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 55 23 2 170 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3338 ordered_query1543 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0180_1601 :
    rowColumnCheck integerGrams directData pair0180 1601 = true :=
  row_decoded_column integerGrams directData pair0180 pair1601 1601 pair_query1601.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1601 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180
    pair1601 2 49 30 56 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0180.permutations pair_query1601.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0180 pair1601 180 1601 17 1 2 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1601 holo_map017
    holo_dim1 holo_nums1 entry_holo1_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 30 56 49 168 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0164 ordered_query3801 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 56
    30 49 185 3 0 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0190 ordered_query2059 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 30 56 2 185 3 8 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3313 ordered_query3754 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 56
    30 2 168 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3339 ordered_query2012 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0180_1833 :
    rowColumnCheck integerGrams directData pair0180 1833 = true :=
  row_decoded_column integerGrams directData pair0180 pair1833 1833 pair_query1833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1833 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair1833 2 49 37 57 0 0 0 0 0 pair_query0180.permutations pair_query1833.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair1833 180 1833 17 1 2 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1833 holo_map017 holo_dim1 holo_nums1 entry_holo1_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    37 57 49 137 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0171 ordered_query3868 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 57 37 49 152 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0191 ordered_query2528 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 37 57 2 152 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3320 ordered_query3821
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 57 37 2 137 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3340 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_1863 :
    rowColumnCheck integerGrams directData pair0180 1863 = true :=
  row_decoded_column integerGrams directData pair0180 pair1863 1863 pair_query1863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1863 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair1863 2 49 38 58 0 0 0 0 0 pair_query0180.permutations pair_query1863.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair1863 180 1863 17 1 2 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1863 holo_map017 holo_dim1 holo_nums1 entry_holo1_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    38 58 49 129 2 8 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0172 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 58 38 49 144 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0192 ordered_query2595 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 38 58 2 144 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3321 ordered_query3888
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 38 2 129 2 22 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3341 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_1892 :
    rowColumnCheck integerGrams directData pair0180 1892 = true :=
  row_decoded_column integerGrams directData pair0180 pair1892 1892 pair_query1892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1892 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair1892 2 49 39 59 0 0 0 0 0 pair_query0180.permutations pair_query1892.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair1892 180 1892 17 1 2 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1892 holo_map017 holo_dim1 holo_nums1 entry_holo1_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 59 49 1 1 2 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 39 49 16 1 2 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 59 2 16 1 22 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3322 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 39 2 1 1 22 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3342 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0892 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_1920 :
    rowColumnCheck integerGrams directData pair0180 1920 = true :=
  row_decoded_column integerGrams directData pair0180 pair1920 1920 pair_query1920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair1920 2 49 40 60 0 0 0 0 0 pair_query0180.permutations pair_query1920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair1920 180 1920 17 1 2 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1920 holo_map017 holo_dim1 holo_nums1 entry_holo1_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 60 49 9 2 8 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 40 49 24 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query2729 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 40 60 2 24 2 22 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3323 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 60 40 2 9 2 22 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3343 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_1947 :
    rowColumnCheck integerGrams directData pair0180 1947 = true :=
  row_decoded_column integerGrams directData pair0180 pair1947 1947 pair_query1947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1947 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair1947 2 49 41 61 0 0 0 0 0 pair_query0180.permutations pair_query1947.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair1947 180 1947 17 1 2 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1947 holo_map017 holo_dim1 holo_nums1 entry_holo1_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    41 61 49 141 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0175 ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 61 41 49 156 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0195 ordered_query2796 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 41 61 2 156 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3324 ordered_query4089 mixed_map156 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 61 41 2 141 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3344 ordered_query2749 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_1973 :
    rowColumnCheck integerGrams directData pair0180 1973 = true :=
  row_decoded_column integerGrams directData pair0180 pair1973 1973 pair_query1973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1973 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair1973 2 49 42 62 0 0 0 0 0 pair_query0180.permutations pair_query1973.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair1973 180 1973 17 1 2 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1973 holo_map017 holo_dim1 holo_nums1 entry_holo1_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    42 62 49 205 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0176 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 62 42 49 220 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0196 ordered_query2863 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 42 62 2 220 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3325 ordered_query4156 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 62 42 2 205 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3345 ordered_query2816 mixed_map205
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_1998 :
    rowColumnCheck integerGrams directData pair0180 1998 = true :=
  row_decoded_column integerGrams directData pair0180 pair1998 1998 pair_query1998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair1998 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair1998 2 49 43 63 0 0 0 0 0 pair_query0180.permutations pair_query1998.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair1998 180 1998 17 1 2 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query1998 holo_map017 holo_dim1 holo_nums1 entry_holo1_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    43 63 49 201 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0177 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 63 43 49 216 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0197 ordered_query2930 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 43 63 2 216 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3326 ordered_query4223 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 63 43 2 201 3 14 11 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3346 ordered_query2883 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_2022 :
    rowColumnCheck integerGrams directData pair0180 2022 = true :=
  row_decoded_column integerGrams directData pair0180 pair2022 2022 pair_query2022.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2022 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair2022 2 49 44 64 0 0 0 0 0 pair_query0180.permutations pair_query2022.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair2022 180 2022 17 1 2 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2022 holo_map017 holo_dim1 holo_nums1 entry_holo1_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    44 64 49 139 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0178 ordered_query4337 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 64 44 49 154 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0198 ordered_query2997 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 44 64 2 154 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3327 ordered_query4290
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 64 44 2 139 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3347 ordered_query2950 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_2045 :
    rowColumnCheck integerGrams directData pair0180 2045 = true :=
  row_decoded_column integerGrams directData pair0180 pair2045 2045 pair_query2045.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2045 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair2045 2 49 45 65 0 0 0 0 0 pair_query0180.permutations pair_query2045.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair2045 180 2045 17 1 2 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2045 holo_map017 holo_dim1 holo_nums1 entry_holo1_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    45 65 49 171 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0179 ordered_query4404 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 65 45 49 186 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0199 ordered_query3064 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 45 65 2 186 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3328 ordered_query4357
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 65 45 2 171 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3348 ordered_query3017 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0180_2067 :
    rowColumnCheck integerGrams directData pair0180 2067 = true :=
  row_decoded_column integerGrams directData pair0180 pair2067 2067 pair_query2067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0180 pair2067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0180 pair2067 2 49 46 66 0 0 0 0 0 pair_query0180.permutations pair_query2067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0180 pair2067 180 2067 17 1 2 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0180 pair_query2067 holo_map017 holo_dim1 holo_nums1 entry_holo1_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    46 66 49 169 3 0 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0180 ordered_query4471 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 66 46 49 184 3 0 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0200 ordered_query3131 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 46 66 2 184 3 14 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3329 ordered_query4424
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 66 46 2 169 3 14 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3349 ordered_query3084 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_0048 :
    rowColumnCheck integerGrams directData pair0181 48 = true :=
  row_decoded_column integerGrams directData pair0181 pair0048 48 pair_query0048.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0048 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair0048 2 50 0 48 0 0 0 0 0 pair_query0181.permutations pair_query0048.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair0048 181 48 25 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0048 holo_map025 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 0 48
    50 136 1 10 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0134 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0428 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 48 0 50 145 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0182 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 48 2 145 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3350 ordered_query3218 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 0 2 136 1 38 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3398 ordered_query0002 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1520 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_0113 :
    rowColumnCheck integerGrams directData pair0181 113 = true :=
  row_decoded_column integerGrams directData pair0181 pair0113 113 pair_query0113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair0113 2 50 1 47 0 0 0 0 0 pair_query0181.permutations pair_query0113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair0113 181 113 25 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0113 holo_map025 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 1 47
    50 128 1 20 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0135 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0808 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 47 1 50 153 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0181 ordered_query0117 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 1 47 2 153 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3351 ordered_query3151 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 1 2 128 1 18 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3397 ordered_query0069 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0750 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_0181 :
    rowColumnCheck integerGrams directData pair0181 181 = true :=
  row_decoded_column integerGrams directData pair0181 pair0181 181 pair_query0181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0181 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0181 pair0181 2 50 2 50 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0181.permutations
    pair_query0181.permutations (row_hnum_of_cached_queries integerGrams directData pair0181 pair0181 181 181 25 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0181
    pair_query0181 holo_map025 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 50 50 0 0 2 50 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0184 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 50 2 50 25 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0184 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 50 2 25 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query3352 ordered_query3352 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    50 2 2 0 0 50 2 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3400 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3352 (by decide +kernel) )) scalar047_03)

theorem coefficient_0181_0244 :
    rowColumnCheck integerGrams directData pair0181 244 = true :=
  row_decoded_column integerGrams directData pair0181 pair0244 244 pair_query0244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0244 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0181 pair0244 2 50 3 49 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0181.permutations
    pair_query0244.permutations (row_hnum_of_cached_queries integerGrams directData pair0181 pair0244 181 244 25 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0181
    pair_query0244 holo_map025 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 3 49 50 8 1 20 28 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0137 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0828 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    49 3 50 17 1 2 3 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0183 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 49 2 17 1 13 12 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query3353 ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0532 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 49 3 2 8 1 38 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3399 ordered_query0203 mixed_map008 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1550 (by decide +kernel) )) scalar030_02)

theorem coefficient_0181_0371 :
    rowColumnCheck integerGrams directData pair0181 371 = true :=
  row_decoded_column integerGrams directData pair0181 pair0371 371 pair_query0371.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0371 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair0371 2 50 5 51 0 0 0 0 0 pair_query0181.permutations pair_query0371.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair0371 181 371 25 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0371 holo_map025 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 5 51
    50 132 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0139 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 51 5 50 157 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0185 ordered_query0385 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 5 51 2 157 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3355 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 5 2 132 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3401 ordered_query0337 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_0610 :
    rowColumnCheck integerGrams directData pair0181 610 = true :=
  row_decoded_column integerGrams directData pair0181 pair0610 610 pair_query0610.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0610 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair0610 2 50 9 52 0 0 0 0 0 pair_query0181.permutations pair_query0610.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair0610 181 610 25 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0610 holo_map025 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 9 52
    50 196 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0143 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 52 9 50 221 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0186 ordered_query0653 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 9 52 2 221 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3359 ordered_query3486 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 9 2 196 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3402 ordered_query0605 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_0833 :
    rowColumnCheck integerGrams directData pair0181 833 = true :=
  row_decoded_column integerGrams directData pair0181 pair0833 833 pair_query0833.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair0833 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair0833 2 50 13 53 0 0 0 0 0 pair_query0181.permutations pair_query0833.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair0833 181 833 25 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query0833 holo_map025 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 13 53
    50 192 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0147 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 53 13 50 217 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0187 ordered_query0921 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 53 2 217 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3363 ordered_query3553 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 53 13 2 192 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3403 ordered_query0873 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_1040 :
    rowColumnCheck integerGrams directData pair0181 1040 = true :=
  row_decoded_column integerGrams directData pair0181 pair1040 1040 pair_query1040.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1040 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair1040 2 50 17 54 0 0 0 0 0 pair_query0181.permutations pair_query1040.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair1040 181 1040 25 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1040 holo_map025 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 17
    54 50 130 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0151 ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 54 17 50 155 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0188 ordered_query1189 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 17 54 2 155 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3367 ordered_query3620 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54 17 2 130 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3404 ordered_query1141 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_1363 :
    rowColumnCheck integerGrams directData pair0181 1363 = true :=
  row_decoded_column integerGrams directData pair0181 pair1363 1363 pair_query1363.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1363 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair1363 2 50 24 55 0 0 0 0 0 pair_query0181.permutations pair_query1363.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair1363 181 1363 25 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1363 holo_map025 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 24
    55 50 162 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0158 ordered_query3735 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 55 24 50 187 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0189 ordered_query1658 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 24 55 2 187 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3374 ordered_query3687 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 55 24 2 162 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3405 ordered_query1610 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_1637 :
    rowColumnCheck integerGrams directData pair0181 1637 = true :=
  row_decoded_column integerGrams directData pair0181 pair1637 1637 pair_query1637.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1637 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair1637 2 50 31 56 0 0 0 0 0 pair_query0181.permutations pair_query1637.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair1637 181 1637 25 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1637 holo_map025 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 31
    56 50 160 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0165 ordered_query3802 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 56 31 50 185 3 0 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0190 ordered_query2127 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 31 56 2 185 3 10 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3381 ordered_query3754
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 56 31 2 160 2 6 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3406 ordered_query2079 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_1834 :
    rowColumnCheck integerGrams directData pair0181 1834 = true :=
  row_decoded_column integerGrams directData pair0181 pair1834 1834 pair_query1834.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1834 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0181 pair1834 2 50 37 58 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0181.permutations
    pair_query1834.permutations (row_hnum_of_cached_queries integerGrams directData pair0181 pair1834 181 1834 25 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0181
    pair_query1834 holo_map025 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 37 58 50 137 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0171 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    58 37 50 144 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0192 ordered_query2529 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 58 2 144 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query3387 ordered_query3888 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 58 37 2 137 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3408 ordered_query2481 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0181_1862 :
    rowColumnCheck integerGrams directData pair0181 1862 = true :=
  row_decoded_column integerGrams directData pair0181 pair1862 1862 pair_query1862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1862 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181
    pair1862 2 50 38 57 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0181.permutations pair_query1862.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0181 pair1862 181 1862 25 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1862 holo_map025
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 38 57 50 129 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0172 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 57 38 50 152 2 1 26 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0191 ordered_query2596 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 57 2 152 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3388
    ordered_query3821 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 38 2 129 2 21 19
    28 1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query3407 ordered_query2548 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0181_1893 :
    rowColumnCheck integerGrams directData pair0181 1893 = true :=
  row_decoded_column integerGrams directData pair0181 pair1893 1893 pair_query1893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1893 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair1893 2 50 39 60 0 0 0 0 0 pair_query0181.permutations pair_query1893.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair1893 181 1893 25 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1893 holo_map025 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    39 60 50 1 1 2 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0173 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 60 39 50 24 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0194 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39 60 2 24 2 23 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3389 ordered_query4022
    First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 39 2 1 1 23 12 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3410 ordered_query2615 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) )) scalar065_10)

theorem coefficient_0181_1919 :
    rowColumnCheck integerGrams directData pair0181 1919 = true :=
  row_decoded_column integerGrams directData pair0181 pair1919 1919 pair_query1919.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0181 pair1919 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0181 pair1919 2 50 40 59 0 0 0 0 0 pair_query0181.permutations pair_query1919.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0181 pair1919 181 1919 25 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0181 pair_query1919 holo_map025 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2
    40 59 50 9 2 8 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0174 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 2 59 40 50 16 1 2 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0193 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 59 2 16 1 23 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3390 ordered_query3955
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0932 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 40 2 9 2 23 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3409 ordered_query2682 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0182_0182 :
    rowColumnCheck integerGrams directData pair0182 182 = true :=
  row_decoded_column integerGrams directData pair0182 pair0182 182 pair_query0182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0182 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0182 pair0182 2 51 2 51 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0182.permutations
    pair_query0182.permutations (row_hnum_of_cached_queries integerGrams directData pair0182 pair0182 182 182 157 3 0 0 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0182
    pair_query0182 holo_map157 holo_dim3 holo_nums3 entry_holo3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 2 51 51 0 0 2 51 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0136 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0185 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 2 51 2 51 157 3 0 0 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0185 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2 51 2 157 3 11 11 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query3419 ordered_query3419 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0209 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    51 2 2 0 0 51 2 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3468 ordered_query0136 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3419 (by decide +kernel) )) scalar030_06)

theorem coefficient_0182_0307 :
    rowColumnCheck integerGrams directData pair0182 307 = true :=
  row_decoded_column integerGrams directData pair0182 pair0307 307 pair_query0307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0182 pair0307 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0182
    pair0307 2 51 4 49 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0182.permutations pair_query0307.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0182 pair0307 182 307 157 3 0 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0182 pair_query0307 holo_map157
    holo_dim3 holo_nums3 entry_holo3_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 4 49 51 140 2 1 6 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0138 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 2 49 4 51 17 1 2 4 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0183 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 49 2 17 1 14 12 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query3421
    ordered_query3285 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0572 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 4 2 140 2 15 10 28
    1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3466 ordered_query0270 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0430
    (by decide +kernel) )) scalar030_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
