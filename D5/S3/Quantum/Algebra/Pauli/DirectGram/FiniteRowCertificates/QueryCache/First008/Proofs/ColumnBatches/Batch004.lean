/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch004.coefficient_0525_0584
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0525_0584 :
    rowColumnCheck integerGrams directData pair0525 584 = true :=
  row_decoded_column integerGrams directData pair0525 pair0584 584 pair_query0584.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0584 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0525 pair0584 8 25 9 26 0 0 0 0 0 pair_query0525.permutations pair_query0584.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0525 pair0584 525 584 238 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0584 holo_map238 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    26 25 8 1 2 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 26 9 25 230 3 1 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query0628 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0022
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 9 26 8 230 3 9 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1684 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 9 8 8 1 25 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1701 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0525_0638 :
    rowColumnCheck integerGrams directData pair0525 638 = true :=
  row_decoded_column integerGrams directData pair0525 pair0638 638 pair_query0638.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0638 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0525
    pair0638 8 25 10 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0525.permutations pair_query0638.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0525 pair0638 525 638 238 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0638 holo_map238
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 23 25 136 1 2 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0546 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 10 25 102 2 1 3 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0559 ordered_query0695 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0031 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 25 10 23 8 102 2 12 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1685 ordered_query1549 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0346 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 10 8 136 1 15 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1698 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) )) scalar030_03)

theorem coefficient_0525_0695 :
    rowColumnCheck integerGrams directData pair0525 695 = true :=
  row_decoded_column integerGrams directData pair0525 pair0695 695 pair_query0695.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0695 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0525 pair0695 8 25 11 24 0 0 0 0 0 pair_query0525.permutations pair_query0695.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0525 pair0695 525 695 238 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0695 holo_map238 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11
    24 25 128 1 2 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0547 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0115 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 24 11 25 110 3 1 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query0762 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 11 24 8 110 3 9 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1686 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 11 8 128 1 25 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1699 ordered_query0745
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1012 (by decide +kernel) )) scalar065_10)

theorem coefficient_0525_0860 :
    rowColumnCheck integerGrams directData pair0525 860 = true :=
  row_decoded_column integerGrams directData pair0525 pair0860 860 pair_query0860.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0860 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0525 pair0860 8 25 14 27 0 0 0 0 0 pair_query0525.permutations pair_query0860.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0525 pair0860 525 860 238 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0860 holo_map238 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    27 25 140 2 20 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 14 25 98 2 8 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query0963 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0227 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 14 27 8 98 2 12 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1689 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 14 8 140 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0525_1070 :
    rowColumnCheck integerGrams directData pair0525 1070 = true :=
  row_decoded_column integerGrams directData pair0525 pair1070 1070 pair_query1070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair1070 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0525 pair1070 8 25 18 35 0 0 0 0 0 pair_query0525.permutations pair_query1070.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0525 pair1070 525 1070 238 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0525 pair_query1070 holo_map238 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    18 35 25 206 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query2370 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 18 25 32 1 5 32 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1231 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 18 35 8 32 1 22 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1693 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 35 18 8 206 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1710 ordered_query1214 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0525_1208 :
    rowColumnCheck integerGrams directData pair0525 1208 = true :=
  row_decoded_column integerGrams directData pair0525 pair1208 1208 pair_query1208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair1208 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0525 pair1208 8 25 21 32 0 0 0 0 0 pair_query0525.permutations pair_query1208.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0525 pair1208 525 1208 238 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0525 pair_query1208 holo_map238 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 32 25 2 1 5 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query2169 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0232 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 32 21 25 236 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query1432 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 21 32 8 236 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1696 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 32 21 8 2 1 22 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1707 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0895 (by decide +kernel) )) scalar065_10)

theorem coefficient_0526_0223 :
    rowColumnCheck integerGrams directData pair0526 223 = true :=
  row_decoded_column integerGrams directData pair0526 pair0223 223 pair_query0223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0223 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0526
    pair0223 8 26 3 28 (-96808015249798829579142509970) 664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510 pair_query0526.permutations pair_query0223.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0526 pair0223 526 223 230 3 1 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0223 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 28 26 196 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 28 3 26 34 1 5 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query0564 ordered_query0227 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 3 28 8 34 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1745
    ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 3 8 196 2 3 1 28 1
    1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1770 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0085
    (by decide +kernel) )) scalar030_04)

theorem coefficient_0526_0470 :
    rowColumnCheck integerGrams directData pair0526 470 = true :=
  row_decoded_column integerGrams directData pair0526 pair0470 470 pair_query0470.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0470 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0526 pair0470 8 26 7 29 0 0 0 0 0 pair_query0526.permutations pair_query0470.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0526 pair0470 526 470 230 3 1 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0470 holo_map230 holo_dim3 holo_nums3 entry_holo3_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7
    29 26 192 2 20 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 29 7 26 38 2 8 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query0495 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 7 29 8 38 2 13 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1749 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 7 8 192 2 3 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0526_0526 :
    rowColumnCheck integerGrams directData pair0526 526 = true :=
  row_decoded_column integerGrams directData pair0526 pair0526 526 pair_query0526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0526 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0526 pair0526 8 26 8 26 199164090613591000243996319670 (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560) pair_query0526.permutations
    pair_query0526.permutations (row_hnum_of_cached_queries integerGrams directData pair0526 pair0526 526 526 230 3 1 1 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0526
    pair_query0526 holo_map230 holo_dim3 holo_nums3 entry_holo3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 26 26 0 0 8 26 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0562 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 26 8 26 230 3 1 1 18 1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query0562 ordered_query0562 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 8 26 8 230 3 8 8 18 1 1 64675141289472036797976301800 64675141289472036797976301800
    IntegerQuarticData.mixed3 ordered_query1750 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    26 8 8 0 0 26 8 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1768 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1750 (by decide +kernel) )) scalar030_06)

theorem coefficient_0526_0583 :
    rowColumnCheck integerGrams directData pair0526 583 = true :=
  row_decoded_column integerGrams directData pair0526 pair0583 583 pair_query0583.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0583 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0526 pair0583 8 26 9 25 0 0 0 0 0 pair_query0526.permutations pair_query0583.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0526 pair0583 526 583 230 3 1 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0583 holo_map230 holo_dim3 holo_nums3 entry_holo3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9
    25 26 8 1 2 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0545 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 25 9 26 238 3 1 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query0629 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0021
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 9 25 8 238 3 10 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1751 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 9 8 8 1 35 12 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1767 ordered_query0611 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0526_0639 :
    rowColumnCheck integerGrams directData pair0526 639 = true :=
  row_decoded_column integerGrams directData pair0526 pair0639 639 pair_query0639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0639 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0526 pair0639 8 26 10 24 0 0 0 0 0 pair_query0526.permutations pair_query0639.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0526 pair0639 526 639 230 3 1 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0639 holo_map230 holo_dim3 holo_nums3 entry_holo3_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10
    24 26 136 1 2 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0546 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 24 10 26 110 3 1 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query0696 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 10 24 8 110 3 10 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1752 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 24 10 8 136 1 35 12 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1766 ordered_query0678
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1412 (by decide +kernel) )) scalar065_10)

theorem coefficient_0526_0694 :
    rowColumnCheck integerGrams directData pair0526 694 = true :=
  row_decoded_column integerGrams directData pair0526 pair0694 694 pair_query0694.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0694 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0526
    pair0694 8 26 11 23 (-96808015249798829579142509970) 418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950) pair_query0526.permutations pair_query0694.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0526 pair0694 526 694 230 3 1 2 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0694 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 23 26 128 1 2 5 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
    ordered_query0547 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 23 11 26 102 2 1 4 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0559 ordered_query0763 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0032 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 26 11 23 8 102 2 13 10 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1753 ordered_query1549 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 11 8 128 1 15 12 40 1 1 (-401370252770056874005651950)
    (-401370252770056874005651950) IntegerQuarticData.mixed1 ordered_query1765 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0612 (by decide +kernel) )) scalar030_03)

theorem coefficient_0526_0912 :
    rowColumnCheck integerGrams directData pair0526 912 = true :=
  row_decoded_column integerGrams directData pair0526 pair0912 912 pair_query0912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0912 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0526 pair0912 8 26 15 27 0 0 0 0 0 pair_query0526.permutations pair_query0912.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0526 pair0912 526 912 230 3 1 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0912 holo_map230 holo_dim3 holo_nums3 entry_holo3_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    27 26 132 2 20 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0572 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 15 26 98 2 8 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query1031 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 15 27 8 98 2 13 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1757 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0383 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 15 8 132 2 3 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1769 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0109 (by decide +kernel) )) scalar065_10)

theorem coefficient_0526_1118 :
    rowColumnCheck integerGrams directData pair0526 1118 = true :=
  row_decoded_column integerGrams directData pair0526 pair1118 1118 pair_query1118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair1118 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0526 pair1118 8 26 19 35 0 0 0 0 0 pair_query0526.permutations pair_query1118.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0526 pair1118 526 1118 230 3 1 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0526 pair_query1118 holo_map230 holo_dim3 holo_nums3 entry_holo3_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    19 35 26 198 3 1 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0035 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 19 26 32 1 5 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1299 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 19 35 8 32 1 23 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1761 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 35 19 8 198 3 14 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1777 ordered_query1281 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) )) scalar065_10)

theorem coefficient_0526_1209 :
    rowColumnCheck integerGrams directData pair0526 1209 = true :=
  row_decoded_column integerGrams directData pair0526 pair1209 1209 pair_query1209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair1209 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0526 pair1209 8 26 21 33 0 0 0 0 0 pair_query0526.permutations pair_query1209.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0526 pair1209 526 1209 230 3 1 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0526 pair_query1209 holo_map230 holo_dim3 holo_nums3 entry_holo3_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 33 26 2 1 5 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query2237 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 33 21 26 228 3 1 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query1433 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 21 33 8 228 3 14 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1763 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 33 21 8 2 1 23 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1775 ordered_query1415
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_0029 :
    rowColumnCheck integerGrams directData pair0527 29 = true :=
  row_decoded_column integerGrams directData pair0527 pair0029 29 pair_query0029.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0029 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair0029 8 27 0 29 0 0 0 0 0 pair_query0527.permutations pair_query0029.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair0029 527 29 98 2 8 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0029 holo_map098 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0
    29 27 68 1 10 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0435 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 29 0 27 38 2 8 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0565 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 29 8 38 2 17 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1809 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 29 0 8 68 1 25 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1838 ordered_query0008 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1000 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_0286 :
    rowColumnCheck integerGrams directData pair0527 286 = true :=
  row_decoded_column integerGrams directData pair0527 pair0286 286 pair_query0286.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0286 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0527 pair0286 8 27 4 28 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0527.permutations
    pair_query0286.permutations (row_hnum_of_cached_queries integerGrams directData pair0527 pair0286 527 286 98 2 8 9 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query0527 pair_query0286 holo_map098 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 28 27 64 1 20 25 40 (-1) (-1) (-12648297200492626168200029325)
    (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query0540 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0825 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 4 27 34 1 5 4 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0564 ordered_query0295 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 4 28 8 34 1 14 15 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query1813 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0575 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 28 4 8 64 1 35 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1837 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1430 (by decide +kernel) )) scalar030_02)

theorem coefficient_0527_0527 :
    rowColumnCheck integerGrams directData pair0527 527 = true :=
  row_decoded_column integerGrams directData pair0527 pair0527 527 pair_query0527.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0527 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0527 pair0527 8 27 8 27 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0527.permutations
    pair_query0527.permutations (row_hnum_of_cached_queries integerGrams directData pair0527 pair0527 527 527 98 2 8 8 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0527
    pair_query0527 holo_map098 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 27 27 0 0 8 27 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0563 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 27 8 27 98 2 8 8 28 (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0563 ordered_query0563 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 8 27 8 98 2 19 19 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1817 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    27 8 8 0 0 27 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1836 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1817 (by decide +kernel) )) scalar047_03)

theorem coefficient_0527_0749 :
    rowColumnCheck integerGrams directData pair0527 749 = true :=
  row_decoded_column integerGrams directData pair0527 pair0749 749 pair_query0749.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0749 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair0749 8 27 12 23 0 0 0 0 0 pair_query0527.permutations pair_query0749.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair0749 527 749 98 2 8 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0749 holo_map098 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12
    23 27 4 1 20 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0805 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 23 12 27 102 2 1 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0559 ordered_query0831 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0037
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 12 23 8 102 2 18 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1821 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 12 8 4 1 15 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1832 ordered_query0812 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0630 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_0804 :
    rowColumnCheck integerGrams directData pair0527 804 = true :=
  row_decoded_column integerGrams directData pair0527 pair0804 804 pair_query0804.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0804 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair0804 8 27 13 24 0 0 0 0 0 pair_query0527.permutations pair_query0804.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair0804 527 804 98 2 8 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0804 holo_map098 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 13
    24 27 12 2 20 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0549 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 24 13 27 110 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query0898 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0024
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 13 24 8 110 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1822 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 13 8 12 2 12 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0879 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_0858 :
    rowColumnCheck integerGrams directData pair0527 858 = true :=
  row_decoded_column integerGrams directData pair0527 pair0858 858 pair_query0858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0858 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair0858 8 27 14 25 0 0 0 0 0 pair_query0527.permutations pair_query0858.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair0858 527 858 98 2 8 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0858 holo_map098 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 14
    25 27 140 2 20 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0550 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 25 14 27 238 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query0965 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 14 25 8 238 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1823 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 14 8 140 2 12 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1834 ordered_query0946 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_0911 :
    rowColumnCheck integerGrams directData pair0527 911 = true :=
  row_decoded_column integerGrams directData pair0527 pair0911 911 pair_query0911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0911 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair0911 8 27 15 26 0 0 0 0 0 pair_query0527.permutations pair_query0911.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair0911 527 911 98 2 8 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0911 holo_map098 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 15
    26 27 132 2 20 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0551 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 26 15 27 230 3 1 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query1032 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 26 8 230 3 12 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1824 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 15 8 132 2 12 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1835 ordered_query1013 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_0972 :
    rowColumnCheck integerGrams directData pair0527 972 = true :=
  row_decoded_column integerGrams directData pair0527 pair0972 972 pair_query0972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0972 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527
    pair0972 8 27 16 36 (-181455657647865285794310501300) 8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730 pair_query0527.permutations pair_query0972.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0527 pair0972 527 972 98 2 8 10 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0972
    holo_map098 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 36 27 70 2 1 27 28 1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730
    IntegerQuarticData.mixed2 ordered_query0552 ordered_query2439 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    36 16 27 36 2 8 24 28 1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query0572 ordered_query1099 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 16 36 8 36 2 21 19 28 (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query1825 ordered_query2420 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 36 16 8 70 2 22 10 28 (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1845 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) )) scalar047_01)

theorem coefficient_0527_1165 :
    rowColumnCheck integerGrams directData pair0527 1165 = true :=
  row_decoded_column integerGrams directData pair0527 pair1165 1165 pair_query1165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair1165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair1165 8 27 20 35 0 0 0 0 0 pair_query0527.permutations pair_query1165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair1165 527 1165 98 2 8 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query1165 holo_map098 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    20 35 27 66 2 8 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query2372 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 20 27 32 1 5 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1367 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 20 35 8 32 1 24 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1829 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 35 20 8 66 2 23 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1844 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_1210 :
    rowColumnCheck integerGrams directData pair0527 1210 = true :=
  row_decoded_column integerGrams directData pair0527 pair1210 1210 pair_query1210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair1210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair1210 8 27 21 34 0 0 0 0 0 pair_query0527.permutations pair_query1210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair1210 527 1210 98 2 8 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query1210 holo_map098 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 34 27 2 1 5 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query2305 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0234 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 21 27 96 2 8 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query1434 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 21 34 8 96 2 23 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1830 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 34 21 8 2 1 24 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1843 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0975 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_1251 :
    rowColumnCheck integerGrams directData pair0527 1251 = true :=
  row_decoded_column integerGrams directData pair0527 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair1251 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0527 pair1251 8 27 22 30 181455657647865285794310501300 (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675) pair_query0527.permutations
    pair_query1251.permutations (row_hnum_of_cached_queries integerGrams directData pair0527 pair1251 527 1251 98 2 8 11 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0527
    pair_query1251 holo_map098 holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 22 30 27 6 2 8 24 28 1 1 (-34243527198477718498674462165) (-34243527198477718498674462165)
    IntegerQuarticData.mixed2 ordered_query0558 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    30 22 27 100 2 1 27 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query0566 ordered_query1501 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 22 30 8 100 2 22 10 28 1 1 (-8754044484232528676503037730) (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query1831 ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0626 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 27 30 22 8 6 2 21 19 28 1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2 ordered_query1839 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) )) scalar030_00)

theorem coefficient_0527_1980 :
    rowColumnCheck integerGrams directData pair0527 1980 = true :=
  row_decoded_column integerGrams directData pair0527 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair1980 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair1980 8 27 43 45 0 0 0 0 0 pair_query0527.permutations pair_query1980.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair1980 527 1980 98 2 8 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query1980 holo_map098 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    43 45 27 5 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0579 ordered_query3042 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 45 43 27 103 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query2908 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 43 45 8 103 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1852 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 45 43 8 5 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1854 ordered_query2889 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_2175 :
    rowColumnCheck integerGrams directData pair0527 2175 = true :=
  row_decoded_column integerGrams directData pair0527 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair2175 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair2175 8 27 53 55 0 0 0 0 0 pair_query0527.permutations pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair2175 527 2175 98 2 8 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    53 55 27 21 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0589 ordered_query3712 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 55 53 27 119 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query3578 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 53 55 8 119 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1862 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 55 53 8 21 2 6 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1864 ordered_query3559 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0527_2270 :
    rowColumnCheck integerGrams directData pair0527 2270 = true :=
  row_decoded_column integerGrams directData pair0527 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair2270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0527 pair2270 8 27 63 65 0 0 0 0 0 pair_query0527.permutations pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0527 pair2270 527 2270 98 2 8 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0527 pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    63 65 27 20 2 8 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0599 ordered_query4382 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 65 63 27 118 3 0 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0601 ordered_query4248 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 63 65 8 118 3 3 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1872 ordered_query4363
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 65 63 8 20 2 6 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1874 ordered_query4229 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_0023 :
    rowColumnCheck integerGrams directData pair0528 23 = true :=
  row_decoded_column integerGrams directData pair0528 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0023 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0528 pair0023 8 28 0 23 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query0528.permutations
    pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData pair0528 pair0023 528 23 34 1 5 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query0528
    pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0100 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 23 28 68 1 10 5 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    23 0 28 102 2 1 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query0559 ordered_query0028 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 0 23 8 102 2 17 10 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query1876
    ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 0 8 68 1 15 0 40 1 1
    (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query1899 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0600
    (by decide +kernel) )) scalar057_05)

theorem coefficient_0528_0090 :
    rowColumnCheck integerGrams directData pair0528 90 = true :=
  row_decoded_column integerGrams directData pair0528 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0090 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528
    pair0090 8 28 1 24 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0528.permutations pair_query0090.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0528 pair0090 528 90 34 1 5 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0090 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 1 24 28 76 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0537 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 24 1 28 110 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0560 ordered_query0095 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 1 24 8 110 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1877 ordered_query1616 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 1 8 76 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1900 ordered_query0075 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_0528_0156 :
    rowColumnCheck integerGrams directData pair0528 156 = true :=
  row_decoded_column integerGrams directData pair0528 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0156 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528
    pair0156 8 28 2 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0528.permutations pair_query0156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0528 pair0156 528 156 34 1 5 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0156 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 2 25 28 204 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0538 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 25 2 28 238 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0561 ordered_query0162 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 2 25 8 238 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1878 ordered_query1683 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 2 8 204 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0142 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_0528_0221 :
    rowColumnCheck integerGrams directData pair0528 221 = true :=
  row_decoded_column integerGrams directData pair0528 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0221 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528
    pair0221 8 28 3 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0528.permutations pair_query0221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0528 pair0221 528 221 34 1 5 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0221 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 3 26 28 196 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0539 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 26 3 28 230 3 1 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0562 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0018 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 3 26 8 230 3 11 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1879 ordered_query1750 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 3 8 196 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1902 ordered_query0209 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_0528_0285 :
    rowColumnCheck integerGrams directData pair0528 285 = true :=
  row_decoded_column integerGrams directData pair0528 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0285 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0528 pair0285 8 28 4 27 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0528.permutations
    pair_query0285.permutations (row_hnum_of_cached_queries integerGrams directData pair0528 pair0285 528 285 34 1 5 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0528
    pair_query0285 holo_map034 holo_dim1 holo_nums1 entry_holo1_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 27 28 64 1 20 35 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query0540 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0835 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 4 28 98 2 8 9 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0563 ordered_query0296 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 4 27 8 98 2 18 19 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1880 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 27 4 8 64 1 25 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1903 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1030 (by decide +kernel) )) scalar057_01)

theorem coefficient_0528_0528 :
    rowColumnCheck integerGrams directData pair0528 528 = true :=
  row_decoded_column integerGrams directData pair0528 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0528 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0528 pair0528 8 28 8 28 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query0528.permutations
    pair_query0528.permutations (row_hnum_of_cached_queries integerGrams directData pair0528 pair0528 528 528 34 1 5 5 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query0528
    pair_query0528 holo_map034 holo_dim1 holo_nums1 entry_holo1_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 28 28 0 0 8 28 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0564 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 28 8 28 34 1 5 5 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query0564 ordered_query0564 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 8 28 8 34 1 15 15 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query1884 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0615 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 28 28 8 8 0 0 28 8 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query1904 ordered_query0544
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1884 (by decide +kernel) )) scalar057_06)

theorem coefficient_0528_0755 :
    rowColumnCheck integerGrams directData pair0528 755 = true :=
  row_decoded_column integerGrams directData pair0528 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0755 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0528 pair0755 8 28 12 29 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query0528.permutations
    pair_query0755.permutations (row_hnum_of_cached_queries integerGrams directData pair0528 pair0755 528 755 34 1 5 6 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query0528
    pair_query0755 holo_map034 holo_dim1 holo_nums1 entry_holo1_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 29 28 4 1 20 35 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0835 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    29 12 28 38 2 8 9 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query0565 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0233 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 29 8 38 2 18 19 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query1888
    ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 12 8 4 1 25 30 40 1 1
    (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query1905 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1030
    (by decide +kernel) )) scalar057_01)

theorem coefficient_0528_0966 :
    rowColumnCheck integerGrams directData pair0528 966 = true :=
  row_decoded_column integerGrams directData pair0528 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0966 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair0966 8 28 16 30 0 0 0 0 0 pair_query0528.permutations pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair0966 528 966 34 1 5 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    16 30 28 70 2 1 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0552 ordered_query2038 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 30 16 28 100 2 1 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0566 ordered_query1100 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 16 30 8 100 2 21 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1892 ordered_query2018
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 30 16 8 70 2 21 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1906 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0598 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_1017 :
    rowColumnCheck integerGrams directData pair0528 1017 = true :=
  row_decoded_column integerGrams directData pair0528 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair1017 8 28 17 31 0 0 0 0 0 pair_query0528.permutations pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair1017 528 1017 34 1 5 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    17 31 28 78 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0553 ordered_query2105 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 31 17 28 108 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0567 ordered_query1167 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 17 31 8 108 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1893 ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 31 17 8 78 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1907 ordered_query1147 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_1067 :
    rowColumnCheck integerGrams directData pair0528 1067 = true :=
  row_decoded_column integerGrams directData pair0528 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair1067 8 28 18 32 0 0 0 0 0 pair_query0528.permutations pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair1067 528 1067 34 1 5 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    18 32 28 206 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0554 ordered_query2172 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 32 18 28 236 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0568 ordered_query1234 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 18 32 8 236 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1894 ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 32 18 8 206 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1908 ordered_query1214 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_1116 :
    rowColumnCheck integerGrams directData pair0528 1116 = true :=
  row_decoded_column integerGrams directData pair0528 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair1116 8 28 19 33 0 0 0 0 0 pair_query0528.permutations pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair1116 528 1116 34 1 5 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    19 33 28 198 3 1 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0555 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0034 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 33 19 28 228 3 1 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0569 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 33 8 228 3 15 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1895 ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 33 19 8 198 3 15 8 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1909 ordered_query1281 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0278 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_1164 :
    rowColumnCheck integerGrams directData pair0528 1164 = true :=
  row_decoded_column integerGrams directData pair0528 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair1164 8 28 20 34 0 0 0 0 0 pair_query0528.permutations pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair1164 528 1164 34 1 5 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    20 34 28 66 2 8 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0556 ordered_query2306 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 20 28 96 2 8 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query1368 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 20 34 8 96 2 22 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1896 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 34 20 8 66 2 22 19 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query1910 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_1211 :
    rowColumnCheck integerGrams directData pair0528 1211 = true :=
  row_decoded_column integerGrams directData pair0528 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair1211 8 28 21 35 0 0 0 0 0 pair_query0528.permutations pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair1211 528 1211 34 1 5 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 35 28 2 1 5 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query2373 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0235 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 21 28 32 1 5 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1435 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 21 35 8 32 1 25 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1897 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 35 21 8 2 1 25 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1911 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1015 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_1257 :
    rowColumnCheck integerGrams directData pair0528 1257 = true :=
  row_decoded_column integerGrams directData pair0528 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair1257 8 28 22 36 0 0 0 0 0 pair_query0528.permutations pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair1257 528 1257 34 1 5 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    22 36 28 6 2 8 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 22 28 36 2 8 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 36 8 36 2 22 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1898 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 36 22 8 6 2 22 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1912 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0635 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_1821 :
    rowColumnCheck integerGrams directData pair0528 1821 = true :=
  row_decoded_column integerGrams directData pair0528 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1821 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528
    pair1821 8 28 37 45 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0528.permutations pair_query1821.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0528 pair1821 528 1821 34 1 5 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1821 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 37 45 28 69 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0573 ordered_query3043 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 45 37 28 103 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0581 ordered_query2507 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 37 45 8 103 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1913 ordered_query3023 mixed_map103
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 45 37 8 69 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1921 ordered_query2487 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0528_2004 :
    rowColumnCheck integerGrams directData pair0528 2004 = true :=
  row_decoded_column integerGrams directData pair0528 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair2004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair2004 8 28 44 46 0 0 0 0 0 pair_query0528.permutations pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair2004 528 2004 34 1 5 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    44 46 28 71 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0580 ordered_query3110 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 46 44 28 101 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0582 ordered_query2976 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 44 46 8 101 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1920 ordered_query3090
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 46 44 8 71 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1922 ordered_query2956 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_2076 :
    rowColumnCheck integerGrams directData pair0528 2076 = true :=
  row_decoded_column integerGrams directData pair0528 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair2076 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528
    pair2076 8 28 47 55 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0528.permutations pair_query2076.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0528 pair2076 528 2076 34 1 5 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0528 pair_query2076 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 47 55 28 85 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0583 ordered_query3713 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 55 47 28 119 3 0 7 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0591 ordered_query3177 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 28 47 55 8 119 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query1923 ordered_query3693 mixed_map119
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 55 47 8 85 2 6 10 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1931 ordered_query3157 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0528_2189 :
    rowColumnCheck integerGrams directData pair0528 2189 = true :=
  row_decoded_column integerGrams directData pair0528 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair2189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair2189 8 28 54 56 0 0 0 0 0 pair_query0528.permutations pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair2189 528 2189 34 1 5 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    54 56 28 87 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0590 ordered_query3780 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 56 54 28 117 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0592 ordered_query3646 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 54 56 8 117 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1930 ordered_query3760
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 56 54 8 87 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1932 ordered_query3626 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0528_2231 :
    rowColumnCheck integerGrams directData pair0528 2231 = true :=
  row_decoded_column integerGrams directData pair0528 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair2231 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528
    pair2231 8 28 57 65 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query0528.permutations pair_query2231.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0528 pair2231 528 2231 34 1 5 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query0528 pair_query2231 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 57 65 28 84 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query0593 ordered_query4383 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 65
    57 28 118 3 0 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query0601 ordered_query3847 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 57 65 8 118 3 2 11 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query1933 ordered_query4363 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 65
    57 8 84 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query1941 ordered_query3827 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_0528_2274 :
    rowColumnCheck integerGrams directData pair0528 2274 = true :=
  row_decoded_column integerGrams directData pair0528 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair2274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0528 pair2274 8 28 64 66 0 0 0 0 0 pair_query0528.permutations pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0528 pair2274 528 2274 34 1 5 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query0528 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    64 66 28 86 3 0 13 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0600 ordered_query4450 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 66 64 28 116 3 0 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0602 ordered_query4316 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 64 66 8 116 3 5 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1940 ordered_query4430
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 66 64 8 86 3 5 11 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1942 ordered_query4296 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0101 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_0027 :
    rowColumnCheck integerGrams directData pair0529 27 = true :=
  row_decoded_column integerGrams directData pair0529 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair0027 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair0027 8 29 0 27 0 0 0 0 0 pair_query0529.permutations pair_query0027.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair0027 529 27 38 2 8 0 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query0027 holo_map038 holo_dim2 holo_nums2 entry_holo2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 27
    29 68 1 10 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0536 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0425 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 27 0 29 98 2 8 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0563 ordered_query0029 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0224 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 0 27 8 98 2 17 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1943 ordered_query1817 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 0 8 68 1 35 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1970 ordered_query0008 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1400 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_0281 :
    rowColumnCheck integerGrams directData pair0529 281 = true :=
  row_decoded_column integerGrams directData pair0529 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair0281 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair0281 8 29 4 23 0 0 0 0 0 pair_query0529.permutations pair_query0281.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair0281 529 281 38 2 8 1 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query0281 holo_map038 holo_dim2 holo_nums2 entry_holo2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4 23
    29 64 1 20 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0805 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 23 4 29 102 2 1 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0559 ordered_query0297 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0036
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 4 23 8 102 2 19 10 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1947 ordered_query1549 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 4 8 64 1 15 30 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0276 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0630 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_0344 :
    rowColumnCheck integerGrams directData pair0529 344 = true :=
  row_decoded_column integerGrams directData pair0529 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair0344 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair0344 8 29 5 24 0 0 0 0 0 pair_query0529.permutations pair_query0344.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair0344 529 344 38 2 8 2 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query0344 holo_map038 holo_dim2 holo_nums2 entry_holo2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 5 24
    29 72 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0541 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 24 5 29 110 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0560 ordered_query0364 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0023
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 5 24 8 110 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1948 ordered_query1616 mixed_map110 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 5 8 72 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1967 ordered_query0343 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_0406 :
    rowColumnCheck integerGrams directData pair0529 406 = true :=
  row_decoded_column integerGrams directData pair0529 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair0406 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair0406 8 29 6 25 0 0 0 0 0 pair_query0529.permutations pair_query0406.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair0406 529 406 38 2 8 3 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query0406 holo_map038 holo_dim2 holo_nums2 entry_holo2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 6 25
    29 200 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0542 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 25 6 29 238 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0561 ordered_query0431 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 6 25 8 238 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1949 ordered_query1683 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 6 8 200 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1968 ordered_query0410 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_0467 :
    rowColumnCheck integerGrams directData pair0529 467 = true :=
  row_decoded_column integerGrams directData pair0529 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair0467 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair0467 8 29 7 26 0 0 0 0 0 pair_query0529.permutations pair_query0467.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair0467 529 467 38 2 8 4 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query0467 holo_map038 holo_dim2 holo_nums2 entry_holo2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 7 26
    29 192 2 20 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0543 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0563 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 26 7 29 230 3 1 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0562 ordered_query0498 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 26 8 230 3 13 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1950 ordered_query1750 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0242 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 7 8 192 2 12 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0477 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0361 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_0529 :
    rowColumnCheck integerGrams directData pair0529 529 = true :=
  row_decoded_column integerGrams directData pair0529 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair0529 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0529 pair0529 8 29 8 29 189990869593946265238772052675 (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980) pair_query0529.permutations
    pair_query0529.permutations (row_hnum_of_cached_queries integerGrams directData pair0529 pair0529 529 529 38 2 8 8 14 1 1 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2 pair_query0529
    pair_query0529 holo_map038 holo_dim2 holo_nums2 entry_holo2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 29 29 0 0 8 29 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980)
    IntegerQuarticData.mixed0 ordered_query0544 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0565 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 8 29 8 29 38 2 8 8 28 1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query0565 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0232 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8 29 8 38 2 19 19 28 1 1 63741653052967504025033587965 63741653052967504025033587965
    IntegerQuarticData.mixed2 ordered_query1951 ordered_query1951 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0551 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    29 8 8 0 0 29 8 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query1972 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1951 (by decide +kernel) )) scalar047_03)

theorem coefficient_0529_0754 :
    rowColumnCheck integerGrams directData pair0529 754 = true :=
  row_decoded_column integerGrams directData pair0529 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair0754 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0529 pair0754 8 29 12 28 (-184442809528552495319483134050) (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325) pair_query0529.permutations
    pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData pair0529 pair0754 529 754 38 2 8 9 14 1 1 (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2 pair_query0529
    pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 12 28 29 4 1 20 25 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325)
    IntegerQuarticData.mixed1 ordered_query0548 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0825 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    28 12 29 34 1 5 6 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query0564 ordered_query0833 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0206 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 12 28 8 34 1 16 15 40 1 1 56544334180757666293273558335 56544334180757666293273558335
    IntegerQuarticData.mixed1 ordered_query1955 ordered_query1884 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 28 12 8 4 1 35 30 40 1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query1971 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1430 (by decide +kernel) )) scalar030_02)

theorem coefficient_0529_0970 :
    rowColumnCheck integerGrams directData pair0529 970 = true :=
  row_decoded_column integerGrams directData pair0529 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair0970 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0529 pair0970 8 29 16 34 181455657647865285794310501300 (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730) pair_query0529.permutations
    pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData pair0529 pair0970 529 970 38 2 8 10 14 1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query0529
    pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 16 34 29 70 2 1 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730)
    IntegerQuarticData.mixed2 ordered_query0552 ordered_query2307 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    34 16 29 96 2 8 24 28 (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query0570 ordered_query1101 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 16 34 8 96 2 21 19 28 (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query1959 ordered_query2286 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 34 16 8 70 2 23 10 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query1977 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) )) scalar047_00)

theorem coefficient_0529_1160 :
    rowColumnCheck integerGrams directData pair0529 1160 = true :=
  row_decoded_column integerGrams directData pair0529 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair1160 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529
    pair1160 8 29 20 30 (-181455657647865285794310501300) 34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675 pair_query0529.permutations pair_query1160.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0529 pair1160 529 1160 38 2 8 11 14 1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query0529 pair_query1160 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20 30 29 66 2 8 24 28 (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
    ordered_query0556 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 20 29 100 2 1 26 28 1 1
    8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query0566 ordered_query1369 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 20 30 8 100 2 23 10 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query1963
    ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0654 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 20 8 66 2 21 19 28
    1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2 ordered_query1973 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0607
    (by decide +kernel) )) scalar030_01)

theorem coefficient_0529_1212 :
    rowColumnCheck integerGrams directData pair0529 1212 = true :=
  row_decoded_column integerGrams directData pair0529 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair1212 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair1212 8 29 21 36 0 0 0 0 0 pair_query0529.permutations pair_query1212.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair1212 529 1212 38 2 8 12 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query1212 holo_map038 holo_dim2 holo_nums2 entry_holo2_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    21 36 29 2 1 5 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0557 ordered_query2441 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0236 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 21 29 36 2 8 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21 36 8 36 2 23 19 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1964 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 36 21 8 2 1 26 15 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query1979 ordered_query1415 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1055 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_1256 :
    rowColumnCheck integerGrams directData pair0529 1256 = true :=
  row_decoded_column integerGrams directData pair0529 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair1256 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair1256 8 29 22 35 0 0 0 0 0 pair_query0529.permutations pair_query1256.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair1256 529 1256 38 2 8 13 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query1256 holo_map038 holo_dim2 holo_nums2 entry_holo2_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    22 35 29 6 2 8 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0558 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0250 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 35 22 29 32 1 5 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0571 ordered_query1503 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 22 35 8 32 1 26 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1965 ordered_query2353
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 22 8 6 2 23 19 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1978 ordered_query1482 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0663 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_1931 :
    rowColumnCheck integerGrams directData pair0529 1931 = true :=
  row_decoded_column integerGrams directData pair0529 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair1931 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair1931 8 29 41 45 0 0 0 0 0 pair_query0529.permutations pair_query1931.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair1931 529 1931 38 2 8 5 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query1931 holo_map038 holo_dim2 holo_nums2 entry_holo2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 41
    45 29 65 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0577 ordered_query3044 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 45 41 29 103 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0581 ordered_query2776 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 41 45 8 103 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1984 ordered_query3023 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 45 41 8 65 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1988 ordered_query2755 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_2146 :
    rowColumnCheck integerGrams directData pair0529 2146 = true :=
  row_decoded_column integerGrams directData pair0529 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair2146 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair2146 8 29 51 55 0 0 0 0 0 pair_query0529.permutations pair_query2146.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair2146 529 2146 38 2 8 6 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query2146 holo_map038 holo_dim2 holo_nums2 entry_holo2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 51
    55 29 81 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0587 ordered_query3714 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 55 51 29 119 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0591 ordered_query3446 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 51 55 8 119 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1994 ordered_query3693 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 55 51 8 81 2 6 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1998 ordered_query3425 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0529_2261 :
    rowColumnCheck integerGrams directData pair0529 2261 = true :=
  row_decoded_column integerGrams directData pair0529 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0529 pair2261 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0529 pair2261 8 29 61 65 0 0 0 0 0 pair_query0529.permutations pair_query2261.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0529 pair2261 529 2261 38 2 8 7 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0529 pair_query2261 holo_map038 holo_dim2 holo_nums2 entry_holo2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 61
    65 29 80 2 8 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0597 ordered_query4384 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0239 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 65 61 29 118 3 0 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0601 ordered_query4116 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 61 65 8 118 3 4 11 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2004 ordered_query4363
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 65 61 8 80 2 6 19 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2008 ordered_query4095 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0187 (by decide +kernel) )) scalar065_10)

theorem coefficient_0530_0035 :
    rowColumnCheck integerGrams directData pair0530 35 = true :=
  row_decoded_column integerGrams directData pair0530 pair0035 35 pair_query0035.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair0035 23865452385123749400000000000 0 4 (67398836537597635182308316120 +
    ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0530 pair0035 8 30 0 35 67398836537597635182308316120 (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110) pair_query0530.permutations
    pair_query0035.permutations (row_hnum_of_cached_queries integerGrams directData pair0530 pair0035 530 35 100 2 1 0 14 1 1 67398836537597635182308316120 67398836537597635182308316120 _ _ IntegerQuarticData.holo2 pair_query0530
    pair_query0035 holo_map100 holo_dim2 holo_nums2 entry_holo2_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 0 35 30 68 1 10 16 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query0536 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0416 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    35 0 30 32 1 5 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query0571 ordered_query0030 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 35 8 32 1 10 15 40 1 1 (-39631453122590399246896669950) (-39631453122590399246896669950)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query2353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0415 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 35 0 8 68 1 6 0 40 1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1 ordered_query2045 ordered_query0008 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0240 (by decide +kernel) )) scalar030_05)

theorem coefficient_0530_0294 :
    rowColumnCheck integerGrams directData pair0530 294 = true :=
  row_decoded_column integerGrams directData pair0530 pair0294 294 pair_query0294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair0294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0530 pair0294 8 30 4 36 0 0 0 0 0 pair_query0530.permutations pair_query0294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0530 pair0294 530 294 100 2 1 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0530 pair_query0294 holo_map100 holo_dim2 holo_nums2 entry_holo2_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 4
    36 30 64 1 20 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0540 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 36 4 30 36 2 8 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0572 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 36 8 36 2 10 19 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2014 ordered_query2420
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 4 8 64 1 6 30 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2046 ordered_query0276 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_0530_0530 :
    rowColumnCheck integerGrams directData pair0530 530 = true :=
  row_decoded_column integerGrams directData pair0530 pair0530 530 pair_query0530.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair0530 23865452385123749400000000000 16 4 (59470379323669476077822786880 +
    (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0530
    pair0530 8 30 8 30 59470379323669476077822786880 47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960 pair_query0530.permutations pair_query0530.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0530 pair0530 530 530 100 2 1 1 14 1 1 59470379323669476077822786880 59470379323669476077822786880 _ _ IntegerQuarticData.holo2 pair_query0530 pair_query0530 holo_map100 holo_dim2
    holo_nums2 entry_holo2_0015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 8 30 30 0 0 8 30 67 1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query0544
    ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0566 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 30 8 30 100 2 1 1 28 1
    1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query0566 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 30 8 100 2 10 10 28 1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2 ordered_query2018
    ordered_query2018 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0290 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 8 8 0 0 30 8 67 1
    1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0 ordered_query2040 ordered_query0544 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2018 (by decide +kernel) )) scalar030_07)

theorem coefficient_0530_0589 :
    rowColumnCheck integerGrams directData pair0530 589 = true :=
  row_decoded_column integerGrams directData pair0530 pair0589 589 pair_query0589.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair0589 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0530 pair0589 8 30 9 31 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0530.permutations
    pair_query0589.permutations (row_hnum_of_cached_queries integerGrams directData pair0530 pair0589 530 589 100 2 1 2 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0530
    pair_query0589 holo_map100 holo_dim2 holo_nums2 entry_holo2_0016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 9 31 30 8 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0545 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    31 9 30 108 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0567 ordered_query0633 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9 31 8 108 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2019
    ordered_query2085 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 9 8 8 1 6 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0611 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0252
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0530_0647 :
    rowColumnCheck integerGrams directData pair0530 647 = true :=
  row_decoded_column integerGrams directData pair0530 pair0647 647 pair_query0647.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair0647 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0530 pair0647 8 30 10 32 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0530.permutations
    pair_query0647.permutations (row_hnum_of_cached_queries integerGrams directData pair0530 pair0647 530 647 100 2 1 3 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0530
    pair_query0647 holo_map100 holo_dim2 holo_nums2 entry_holo2_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 10 32 30 136 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0546 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    32 10 30 236 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0568 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10 32 8 236 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2020
    ordered_query2152 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 10 8 136 1 6 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0678 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0252
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0530_0704 :
    rowColumnCheck integerGrams directData pair0530 704 = true :=
  row_decoded_column integerGrams directData pair0530 pair0704 704 pair_query0704.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair0704 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0530 pair0704 8 30 11 33 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0530.permutations
    pair_query0704.permutations (row_hnum_of_cached_queries integerGrams directData pair0530 pair0704 530 704 100 2 1 4 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0530
    pair_query0704 holo_map100 holo_dim2 holo_nums2 entry_holo2_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 11 33 30 128 1 2 16 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0547 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    33 11 30 228 3 1 2 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0569 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11 33 8 228 3 7 8 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2021
    ordered_query2219 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 11 8 128 1 6 12 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0745 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0252
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0530_0760 :
    rowColumnCheck integerGrams directData pair0530 760 = true :=
  row_decoded_column integerGrams directData pair0530 pair0760 760 pair_query0760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair0760 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0530 pair0760 8 30 12 34 0 0 0 0 0 pair_query0530.permutations pair_query0760.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0530 pair0760 530 760 100 2 1 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0530 pair_query0760 holo_map100 holo_dim2 holo_nums2 entry_holo2_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    12 34 30 4 1 20 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0548 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0816 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 34 12 30 96 2 8 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0570 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 34 8 96 2 10 19 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2022 ordered_query2286
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0299 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 12 8 4 1 6 30 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2044 ordered_query0812 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0270 (by decide +kernel) )) scalar065_10)

theorem coefficient_0530_0964 :
    rowColumnCheck integerGrams directData pair0530 964 = true :=
  row_decoded_column integerGrams directData pair0530 pair0964 964 pair_query0964.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair0964 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0530 pair0964 8 30 16 28 0 0 0 0 0 pair_query0530.permutations pair_query0964.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0530 pair0964 530 964 100 2 1 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0530 pair_query0964 holo_map100 holo_dim2 holo_nums2 entry_holo2_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8
    16 28 30 70 2 1 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0552 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0049 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 8 28 16 30 34 1 5 20 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0564 ordered_query1102 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 28 8 34 1 30 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2026 ordered_query1884
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1215 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28 16 8 70 2 24 10 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2038 ordered_query1080 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0682 (by decide +kernel) )) scalar065_10)

theorem coefficient_0530_1159 :
    rowColumnCheck integerGrams directData pair0530 1159 = true :=
  row_decoded_column integerGrams directData pair0530 pair1159 1159 pair_query1159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0530 pair1159 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0530
    pair1159 8 30 20 29 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query0530.permutations pair_query1159.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0530 pair1159 530 1159 100 2 1 13 14 1 1 (-48757056057902854962638029692) (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query0530 pair_query1159 holo_map100
    holo_dim2 holo_nums2 entry_holo2_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 20 29 30 66 2 8 21 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query0556 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 8 29 20 30 38 2 8 21 28 1
    (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query0565 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0245
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20 29 8 38 2 24 19 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2030 ordered_query1951
    mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 20 8 66 2 24 19 28 1 (-1) (-36054716399599463140659507423)
    36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2039 ordered_query1348 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0691 (by decide +kernel) )) scalar056_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
