/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch000.coefficient_0900_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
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

theorem coefficient_0900_0000 :
    rowColumnCheck integerGrams directData pair0900 0 = true :=
  row_decoded_column integerGrams directData pair0900 pair0000 0 pair_query0000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0000 23865452385123749400000000000 0 1 (13135302069803622023860130040 +
    (-37000754454927371423860130040)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0000 15 15 0 0 13135302069803622023860130040 (-37000754454927371423860130040)
    pair_query0900.permutations pair_query0000.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0000 900 0 0 0 15 0 67 1 1 13135302069803622023860130040 13135302069803622023860130040 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query0000 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1005 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 0 15 192 2 17 0 28 1 1
    (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2 ordered_query1005 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0476
    (by decide +kernel) )) scalar065_00)

theorem coefficient_0900_0067 :
    rowColumnCheck integerGrams directData pair0900 67 = true :=
  row_decoded_column integerGrams directData pair0900 pair0067 67 pair_query0067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0067 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0067 15 15 1 1 4303256926187669454648550998 19562195458936079945351449002
    pair_query0900.permutations pair_query0067.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0067 900 67 0 0 15 1 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query0067 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 1 15 200 2 19 8 28 (-1) (-1)
    19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0540
    (by decide +kernel) )) scalar065_03)

theorem coefficient_0900_0133 :
    rowColumnCheck integerGrams directData pair0900 133 = true :=
  row_decoded_column integerGrams directData pair0900 pair0133 133 pair_query0133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0133 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0133 15 15 2 2 4303256926187669454648550998 19562195458936079945351449002
    pair_query0900.permutations pair_query0133.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0133 900 133 0 0 15 2 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query0133 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 2 15 72 2 19 8 28 1 1
    19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query1007 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0540
    (by decide +kernel) )) scalar065_03)

theorem coefficient_0900_0198 :
    rowColumnCheck integerGrams directData pair0900 198 = true :=
  row_decoded_column integerGrams directData pair0900 pair0198 198 pair_query0198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0198 23865452385123749400000000000 0 1 ((-16854584232044305223091208440) +
    (-7010868153079444176908791560)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0198 15 15 3 3 (-16854584232044305223091208440) (-7010868153079444176908791560)
    pair_query0900.permutations pair_query0198.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0198 900 198 0 0 15 3 67 1 1 (-16854584232044305223091208440) (-16854584232044305223091208440) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0198 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 3 15 64 1
    13 3 40 1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1 ordered_query1008 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0523
    (by decide +kernel) )) scalar065_05)

theorem coefficient_0900_0262 :
    rowColumnCheck integerGrams directData pair0900 262 = true :=
  row_decoded_column integerGrams directData pair0900 pair0262 262 pair_query0262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0262 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0262 15 15 4 4 4303256926187669454648550998 19562195458936079945351449002
    pair_query0900.permutations pair_query0262.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0262 900 262 0 0 15 4 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query0262 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1009 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 4 15 196 2 25 20 28 (-1) (-1)
    19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0720
    (by decide +kernel) )) scalar065_03)

theorem coefficient_0900_0325 :
    rowColumnCheck integerGrams directData pair0900 325 = true :=
  row_decoded_column integerGrams directData pair0900 pair0325 325 pair_query0325.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0325 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0325 15 15 5 5 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query0900.permutations pair_query0325.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0325 900 325 0 0 15 5 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0325 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1010 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 5 15 204 2
    27 22 28 1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query1010 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0778 (by decide +kernel) )) scalar065_07)

theorem coefficient_0900_0387 :
    rowColumnCheck integerGrams directData pair0900 387 = true :=
  row_decoded_column integerGrams directData pair0900 pair0387 387 pair_query0387.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0387 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0387 15 15 6 6 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query0900.permutations pair_query0387.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0387 900 387 0 0 15 6 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0387 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 6 15 76 2
    27 22 28 (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query1011 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0778 (by decide +kernel) )) scalar065_07)

theorem coefficient_0900_0448 :
    rowColumnCheck integerGrams directData pair0900 448 = true :=
  row_decoded_column integerGrams directData pair0900 pair0448 448 pair_query0448.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0448 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0448 15 15 7 7 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query0900.permutations pair_query0448.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0448 900 448 0 0 15 7 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0448 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 7 15 68 1
    33 23 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query1012 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1343 (by decide +kernel) )) scalar065_08)

theorem coefficient_0900_0508 :
    rowColumnCheck integerGrams directData pair0900 508 = true :=
  row_decoded_column integerGrams directData pair0900 pair0508 508 pair_query0508.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0508 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0508 15 15 8 8 4303256926187669454648550998 19562195458936079945351449002
    pair_query0900.permutations pair_query0508.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0508 900 508 0 0 15 8 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query0508 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 8 15 132 2 25 20 28 1 1
    19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0720
    (by decide +kernel) )) scalar065_03)

theorem coefficient_0900_0567 :
    rowColumnCheck integerGrams directData pair0900 567 = true :=
  row_decoded_column integerGrams directData pair0900 pair0567 567 pair_query0567.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0567 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0567 15 15 9 9 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query0900.permutations pair_query0567.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0567 900 567 0 0 15 9 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0567 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 9 15 140 2
    27 22 28 (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query1014 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0778 (by decide +kernel) )) scalar065_07)

theorem coefficient_0900_0625 :
    rowColumnCheck integerGrams directData pair0900 625 = true :=
  row_decoded_column integerGrams directData pair0900 pair0625 625 pair_query0625.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0625 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0625 15 15 10 10 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query0900.permutations pair_query0625.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0625 900 625 0 0 15 10 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0625 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1015 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 10 15 12
    2 27 22 28 1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query1015 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0778 (by decide +kernel) )) scalar065_07)

theorem coefficient_0900_0682 :
    rowColumnCheck integerGrams directData pair0900 682 = true :=
  row_decoded_column integerGrams directData pair0900 pair0682 682 pair_query0682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0682 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0682 15 15 11 11 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query0900.permutations pair_query0682.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0682 900 682 0 0 15 11 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0682 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1016 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 11 15 4 1
    33 23 40 1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query1016 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1343 (by decide +kernel) )) scalar065_08)

theorem coefficient_0900_0738 :
    rowColumnCheck integerGrams directData pair0900 738 = true :=
  row_decoded_column integerGrams directData pair0900 pair0738 738 pair_query0738.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0738 23865452385123749400000000000 0 1 ((-16854584232044305223091208440) +
    (-7010868153079444176908791560)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0738 15 15 12 12 (-16854584232044305223091208440) (-7010868153079444176908791560)
    pair_query0900.permutations pair_query0738.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0738 900 738 0 0 15 12 67 1 1 (-16854584232044305223091208440) (-16854584232044305223091208440) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0738 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 12 15 128
    1 13 3 40 1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1 ordered_query1017 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0523 (by decide +kernel) )) scalar065_05)

theorem coefficient_0900_0793 :
    rowColumnCheck integerGrams directData pair0900 793 = true :=
  row_decoded_column integerGrams directData pair0900 pair0793 793 pair_query0793.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0793 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0793 15 15 13 13 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query0900.permutations pair_query0793.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0793 900 793 0 0 15 13 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0793 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 13 15 136
    1 33 23 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query1018 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1343 (by decide +kernel) )) scalar065_08)

theorem coefficient_0900_0847 :
    rowColumnCheck integerGrams directData pair0900 847 = true :=
  row_decoded_column integerGrams directData pair0900 pair0847 847 pair_query0847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0847 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0847 15 15 14 14 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query0900.permutations pair_query0847.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0847 900 847 0 0 15 14 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0847 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 14 15 8 1
    33 23 40 1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query1019 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1343 (by decide +kernel) )) scalar065_08)

theorem coefficient_0900_0900 :
    rowColumnCheck integerGrams directData pair0900 900 = true :=
  row_decoded_column integerGrams directData pair0900 pair0900 900 pair_query0900.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0900 23865452385123749400000000000 8 1 (128695636848020381690104523970 +
    38362529847845864109895476030) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0900 15 15 15 15 128695636848020381690104523970 38362529847845864109895476030
    pair_query0900.permutations pair_query0900.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0900 900 900 0 0 15 15 67 1 1 128695636848020381690104523970 128695636848020381690104523970 _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0900 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 15 15 0 0
    15 15 67 1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0 ordered_query1020 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1020 (by decide +kernel) )) scalar065_09)

theorem coefficient_0900_0952 :
    rowColumnCheck integerGrams directData pair0900 952 = true :=
  row_decoded_column integerGrams directData pair0900 pair0952 952 pair_query0952.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair0952 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair0952 15 15 16 16 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0900.permutations pair_query0952.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair0952 900 952 0 0 15 16 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query0952 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 16 16 15 194
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query1021 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0900_1003 :
    rowColumnCheck integerGrams directData pair0900 1003 = true :=
  row_decoded_column integerGrams directData pair0900 pair1003 1003 pair_query1003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1003 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1003 15 15 17 17 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1003.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1003 900 1003 0 0 15 17 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1003 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 17 15 202 3 4 9 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1022 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1053 :
    rowColumnCheck integerGrams directData pair0900 1053 = true :=
  row_decoded_column integerGrams directData pair0900 pair1053 1053 pair_query1053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1053 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1053 15 15 18 18 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1053.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1053 900 1053 0 0 15 18 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1053 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 18 15 74 3 4 9 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1023 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1102 :
    rowColumnCheck integerGrams directData pair0900 1102 = true :=
  row_decoded_column integerGrams directData pair0900 pair1102 1102 pair_query1102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1102 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1102 15 15 19 19 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query1102.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1102 900 1102 0 0 15 19 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1102 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 19 15 66
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1024 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_1150 :
    rowColumnCheck integerGrams directData pair0900 1150 = true :=
  row_decoded_column integerGrams directData pair0900 pair1150 1150 pair_query1150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1150 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1150 15 15 20 20 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1150.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1150 900 1150 0 0 15 20 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1150 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 20 15 198 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1025 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1197 :
    rowColumnCheck integerGrams directData pair0900 1197 = true :=
  row_decoded_column integerGrams directData pair0900 pair1197 1197 pair_query1197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1197 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1197 15 15 21 21 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1197.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1197 900 1197 0 0 15 21 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1197 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 21 21 15 134 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1026 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1243 :
    rowColumnCheck integerGrams directData pair0900 1243 = true :=
  row_decoded_column integerGrams directData pair0900 pair1243 1243 pair_query1243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1243 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1243 15 15 22 22 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query1243.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1243 900 1243 0 0 15 22 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1243 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 22 15 130
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1027 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_1288 :
    rowColumnCheck integerGrams directData pair0900 1288 = true :=
  row_decoded_column integerGrams directData pair0900 pair1288 1288 pair_query1288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1288 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1288 15 15 23 23 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0900.permutations pair_query1288.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1288 900 1288 0 0 15 23 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1288 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 23 23 15 226
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query1028 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0900_1332 :
    rowColumnCheck integerGrams directData pair0900 1332 = true :=
  row_decoded_column integerGrams directData pair0900 pair1332 1332 pair_query1332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1332 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1332 15 15 24 24 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1332.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1332 900 1332 0 0 15 24 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1332 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 24 15 234 3 4 9 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1029 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1375 :
    rowColumnCheck integerGrams directData pair0900 1375 = true :=
  row_decoded_column integerGrams directData pair0900 pair1375 1375 pair_query1375.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1375 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1375 15 15 25 25 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1375.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1375 900 1375 0 0 15 25 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1375 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 25 15 106 3 4 9 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1030 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1417 :
    rowColumnCheck integerGrams directData pair0900 1417 = true :=
  row_decoded_column integerGrams directData pair0900 pair1417 1417 pair_query1417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1417 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1417 15 15 26 26 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query1417.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1417 900 1417 0 0 15 26 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1417 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 26 15 98
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1031 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_1458 :
    rowColumnCheck integerGrams directData pair0900 1458 = true :=
  row_decoded_column integerGrams directData pair0900 pair1458 1458 pair_query1458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1458 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1458 15 15 27 27 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1458.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1458 900 1458 0 0 15 27 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1458 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 27 27 15 230 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1032 ordered_query1824 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1498 :
    rowColumnCheck integerGrams directData pair0900 1498 = true :=
  row_decoded_column integerGrams directData pair0900 pair1498 1498 pair_query1498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1498 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1498 15 15 28 28 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1498.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1498 900 1498 0 0 15 28 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1498 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 28 28 15 166 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1033 ordered_query1891 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1537 :
    rowColumnCheck integerGrams directData pair0900 1537 = true :=
  row_decoded_column integerGrams directData pair0900 pair1537 1537 pair_query1537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1537 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1537 15 15 29 29 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query1537.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1537 900 1537 0 0 15 29 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1537 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 29 15 162
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1034 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_1575 :
    rowColumnCheck integerGrams directData pair0900 1575 = true :=
  row_decoded_column integerGrams directData pair0900 pair1575 1575 pair_query1575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1575 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1575 15 15 30 30 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0900.permutations pair_query1575.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1575 900 1575 0 0 15 30 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1575 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 30 30 15 224
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query1035 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0900_1612 :
    rowColumnCheck integerGrams directData pair0900 1612 = true :=
  row_decoded_column integerGrams directData pair0900 pair1612 1612 pair_query1612.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1612 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1612 15 15 31 31 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1612.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1612 900 1612 0 0 15 31 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1612 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 31 15 232 3 4 9 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1036 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1648 :
    rowColumnCheck integerGrams directData pair0900 1648 = true :=
  row_decoded_column integerGrams directData pair0900 pair1648 1648 pair_query1648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1648 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1648 15 15 32 32 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1648.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1648 900 1648 0 0 15 32 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1648 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 32 15 104 3 4 9 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1037 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1683 :
    rowColumnCheck integerGrams directData pair0900 1683 = true :=
  row_decoded_column integerGrams directData pair0900 pair1683 1683 pair_query1683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1683 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1683 15 15 33 33 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query1683.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1683 900 1683 0 0 15 33 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1683 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 33 15 96
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1038 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_1717 :
    rowColumnCheck integerGrams directData pair0900 1717 = true :=
  row_decoded_column integerGrams directData pair0900 pair1717 1717 pair_query1717.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1717 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1717 15 15 34 34 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1717.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1717 900 1717 0 0 15 34 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1717 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 34 34 15 228 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1039 ordered_query2293 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1750 :
    rowColumnCheck integerGrams directData pair0900 1750 = true :=
  row_decoded_column integerGrams directData pair0900 pair1750 1750 pair_query1750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1750 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1750 15 15 35 35 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1750.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1750 900 1750 0 0 15 35 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1750 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 35 35 15 164 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1040 ordered_query2360 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1782 :
    rowColumnCheck integerGrams directData pair0900 1782 = true :=
  row_decoded_column integerGrams directData pair0900 pair1782 1782 pair_query1782.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1782 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1782 15 15 36 36 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query1782.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1782 900 1782 0 0 15 36 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1782 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 36 15 160
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1041 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_1813 :
    rowColumnCheck integerGrams directData pair0900 1813 = true :=
  row_decoded_column integerGrams directData pair0900 pair1813 1813 pair_query1813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1813 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1813 15 15 37 37 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0900.permutations pair_query1813.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1813 900 1813 0 0 15 37 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1813 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 37 37 15 193
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query1042 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0900_1843 :
    rowColumnCheck integerGrams directData pair0900 1843 = true :=
  row_decoded_column integerGrams directData pair0900 pair1843 1843 pair_query1843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1843 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1843 15 15 38 38 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1843.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1843 900 1843 0 0 15 38 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1843 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 38 15 201 3 4 9 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1043 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1872 :
    rowColumnCheck integerGrams directData pair0900 1872 = true :=
  row_decoded_column integerGrams directData pair0900 pair1872 1872 pair_query1872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1872 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1872 15 15 39 39 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1872.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1872 900 1872 0 0 15 39 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1872 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 39 15 73 3 4 9 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1044 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1900 :
    rowColumnCheck integerGrams directData pair0900 1900 = true :=
  row_decoded_column integerGrams directData pair0900 pair1900 1900 pair_query1900.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1900 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1900 15 15 40 40 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query1900.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1900 900 1900 0 0 15 40 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1900 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 40 15 65
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1045 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_1927 :
    rowColumnCheck integerGrams directData pair0900 1927 = true :=
  row_decoded_column integerGrams directData pair0900 pair1927 1927 pair_query1927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1927 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1927 15 15 41 41 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1927.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1927 900 1927 0 0 15 41 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1927 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 41 15 197 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1046 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1953 :
    rowColumnCheck integerGrams directData pair0900 1953 = true :=
  row_decoded_column integerGrams directData pair0900 pair1953 1953 pair_query1953.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1953 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1953 15 15 42 42 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query1953.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1953 900 1953 0 0 15 42 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query1953 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 42 15 133 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1047 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_1978 :
    rowColumnCheck integerGrams directData pair0900 1978 = true :=
  row_decoded_column integerGrams directData pair0900 pair1978 1978 pair_query1978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair1978 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair1978 15 15 43 43 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query1978.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair1978 900 1978 0 0 15 43 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query1978 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 43 15 129
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1048 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_2002 :
    rowColumnCheck integerGrams directData pair0900 2002 = true :=
  row_decoded_column integerGrams directData pair0900 pair2002 2002 pair_query2002.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2002 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2002 15 15 44 44 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2002.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2002 900 2002 0 0 15 44 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2002 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 44 44 15 195
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1049 ordered_query2963 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0900_2025 :
    rowColumnCheck integerGrams directData pair0900 2025 = true :=
  row_decoded_column integerGrams directData pair0900 pair2025 2025 pair_query2025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2025 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2025 15 15 45 45 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2025.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2025 900 2025 0 0 15 45 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2025 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 45 45 15 227
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1050 ordered_query3030 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0900_2047 :
    rowColumnCheck integerGrams directData pair0900 2047 = true :=
  row_decoded_column integerGrams directData pair0900 pair2047 2047 pair_query2047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2047 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2047 15 15 46 46 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2047.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2047 900 2047 0 0 15 46 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2047 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 46 46 15 225
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1051 ordered_query3097 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0900_2068 :
    rowColumnCheck integerGrams directData pair0900 2068 = true :=
  row_decoded_column integerGrams directData pair0900 pair2068 2068 pair_query2068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2068 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2068 15 15 47 47 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0900.permutations pair_query2068.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2068 900 2068 0 0 15 47 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2068 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 47 47 15 209
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query1052 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0900_2088 :
    rowColumnCheck integerGrams directData pair0900 2088 = true :=
  row_decoded_column integerGrams directData pair0900 pair2088 2088 pair_query2088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2088 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2088 15 15 48 48 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query2088.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2088 900 2088 0 0 15 48 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query2088 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 48 15 217 3 4 9 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1053 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_2107 :
    rowColumnCheck integerGrams directData pair0900 2107 = true :=
  row_decoded_column integerGrams directData pair0900 pair2107 2107 pair_query2107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2107 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2107 15 15 49 49 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query2107.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2107 900 2107 0 0 15 49 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query2107 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 49 15 89 3 4 9 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1054 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_2125 :
    rowColumnCheck integerGrams directData pair0900 2125 = true :=
  row_decoded_column integerGrams directData pair0900 pair2125 2125 pair_query2125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2125 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2125 15 15 50 50 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query2125.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2125 900 2125 0 0 15 50 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2125 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 50 15 81
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1055 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_2142 :
    rowColumnCheck integerGrams directData pair0900 2142 = true :=
  row_decoded_column integerGrams directData pair0900 pair2142 2142 pair_query2142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2142 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2142 15 15 51 51 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query2142.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2142 900 2142 0 0 15 51 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query2142 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 51 15 213 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1056 ordered_query3432 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_2158 :
    rowColumnCheck integerGrams directData pair0900 2158 = true :=
  row_decoded_column integerGrams directData pair0900 pair2158 2158 pair_query2158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2158 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2158 15 15 52 52 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query2158.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2158 900 2158 0 0 15 52 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query2158 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 52 52 15 149 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1057 ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_2173 :
    rowColumnCheck integerGrams directData pair0900 2173 = true :=
  row_decoded_column integerGrams directData pair0900 pair2173 2173 pair_query2173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2173 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2173 15 15 53 53 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query2173.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2173 900 2173 0 0 15 53 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2173 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 53 15 145
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1058 ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_2187 :
    rowColumnCheck integerGrams directData pair0900 2187 = true :=
  row_decoded_column integerGrams directData pair0900 pair2187 2187 pair_query2187.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2187 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2187 15 15 54 54 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2187.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2187 900 2187 0 0 15 54 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2187 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 54 54 15 211
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1059 ordered_query3633 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0900_2200 :
    rowColumnCheck integerGrams directData pair0900 2200 = true :=
  row_decoded_column integerGrams directData pair0900 pair2200 2200 pair_query2200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2200 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2200 15 15 55 55 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2200.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2200 900 2200 0 0 15 55 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2200 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 55 55 15 243
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1060 ordered_query3700 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0900_2212 :
    rowColumnCheck integerGrams directData pair0900 2212 = true :=
  row_decoded_column integerGrams directData pair0900 pair2212 2212 pair_query2212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2212 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2212 15 15 56 56 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2212.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2212 900 2212 0 0 15 56 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2212 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 56 56 15 241
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1061 ordered_query3767 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0900_2223 :
    rowColumnCheck integerGrams directData pair0900 2223 = true :=
  row_decoded_column integerGrams directData pair0900 pair2223 2223 pair_query2223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2223 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2223 15 15 57 57 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0900.permutations pair_query2223.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2223 900 2223 0 0 15 57 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2223 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 57 57 15 208
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query1062 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0900_2233 :
    rowColumnCheck integerGrams directData pair0900 2233 = true :=
  row_decoded_column integerGrams directData pair0900 pair2233 2233 pair_query2233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2233 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2233 15 15 58 58 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query2233.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2233 900 2233 0 0 15 58 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query2233 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 58 15 216 3 4 9 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1063 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_2242 :
    rowColumnCheck integerGrams directData pair0900 2242 = true :=
  row_decoded_column integerGrams directData pair0900 pair2242 2242 pair_query2242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2242 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2242 15 15 59 59 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query2242.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2242 900 2242 0 0 15 59 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query2242 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 59 15 88 3 4 9 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1064 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0081
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_2250 :
    rowColumnCheck integerGrams directData pair0900 2250 = true :=
  row_decoded_column integerGrams directData pair0900 pair2250 2250 pair_query2250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2250 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2250 15 15 60 60 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query2250.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2250 900 2250 0 0 15 60 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2250 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 60 15 80
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1065 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_2257 :
    rowColumnCheck integerGrams directData pair0900 2257 = true :=
  row_decoded_column integerGrams directData pair0900 pair2257 2257 pair_query2257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2257 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2257 15 15 61 61 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query2257.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2257 900 2257 0 0 15 61 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query2257 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61 61 15 212 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1066 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_2263 :
    rowColumnCheck integerGrams directData pair0900 2263 = true :=
  row_decoded_column integerGrams directData pair0900 pair2263 2263 pair_query2263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2263 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2263 15 15 62 62 234991000459037721666828060 23630461384664711678333171940
    pair_query0900.permutations pair_query2263.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2263 900 2263 0 0 15 62 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0900 pair_query2263 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 62 62 15 148 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1067 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0900_2268 :
    rowColumnCheck integerGrams directData pair0900 2268 = true :=
  row_decoded_column integerGrams directData pair0900 pair2268 2268 pair_query2268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2268 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2268 15 15 63 63 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0900.permutations pair_query2268.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2268 900 2268 0 0 15 63 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2268 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 63 15 144
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1068 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0900_2272 :
    rowColumnCheck integerGrams directData pair0900 2272 = true :=
  row_decoded_column integerGrams directData pair0900 pair2272 2272 pair_query2272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2272 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2272 15 15 64 64 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2272.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2272 900 2272 0 0 15 64 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2272 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 64 64 15 210
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1069 ordered_query4303 mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0900_2275 :
    rowColumnCheck integerGrams directData pair0900 2275 = true :=
  row_decoded_column integerGrams directData pair0900 pair2275 2275 pair_query2275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2275 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2275 15 15 65 65 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2275.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2275 900 2275 0 0 15 65 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2275 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 65 65 15 242
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1070 ordered_query4370 mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0900_2277 :
    rowColumnCheck integerGrams directData pair0900 2277 = true :=
  row_decoded_column integerGrams directData pair0900 pair2277 2277 pair_query2277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0900 pair2277 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0900 pair2277 15 15 66 66 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0900.permutations pair_query2277.permutations (row_hnum_of_cached_queries integerGrams directData pair0900 pair2277 900 2277 0 0 15 66 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0900 pair_query2277 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 66 66 15 240
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1071 ordered_query4437 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0005 (by decide +kernel) )) scalar065_02)

theorem coefficient_0901_0217 :
    rowColumnCheck integerGrams directData pair0901 217 = true :=
  row_decoded_column integerGrams directData pair0901 pair0217 217 pair_query0217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0217 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0901
    pair0217 15 16 3 22 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0901.permutations pair_query0217.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0901 pair0217 901 217 194 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0217 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 22 16 64 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1008 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 3 16 130 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1027 ordered_query0217 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 3 22 15 130 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1075 ordered_query1489 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 3 15 64 1 4 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0163 (by decide +kernel) )) scalar036_02)

theorem coefficient_0901_0462 :
    rowColumnCheck integerGrams directData pair0901 462 = true :=
  row_decoded_column integerGrams directData pair0901 pair0462 462 pair_query0462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0462 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0901 pair0462 15 16 7 21 0 0 0 0 0 pair_query0901.permutations pair_query0462.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0901 pair0462 901 462 194 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0462 holo_map194 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7
    21 16 68 1 33 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 21 7 16 134 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1026 ordered_query0485 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 7 21 15 134 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1079 ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 7 15 68 1 4 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) )) scalar065_10)

theorem coefficient_0901_0691 :
    rowColumnCheck integerGrams directData pair0901 691 = true :=
  row_decoded_column integerGrams directData pair0901 pair0691 691 pair_query0691.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0691 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0901 pair0691 15 16 11 20 0 0 0 0 0 pair_query0901.permutations pair_query0691.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0901 pair0691 901 691 194 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0691 holo_map194 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 20 16 4 1 33 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query1356 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 20 11 16 198 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1025 ordered_query0753 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 11 20 15 198 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1083 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 20 11 15 4 1 4 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1092 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) )) scalar065_10)

theorem coefficient_0901_0745 :
    rowColumnCheck integerGrams directData pair0901 745 = true :=
  row_decoded_column integerGrams directData pair0901 pair0745 745 pair_query0745.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0745 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0901
    pair0745 15 16 12 19 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0901.permutations pair_query0745.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0901 pair0745 901 745 194 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0745 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 19 16 128 1 13 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1017 ordered_query1289 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 12 16 66 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1024 ordered_query0820 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 12 19 15 66 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1084 ordered_query1288 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 19 12 15 128 1 4 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1091 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0163 (by decide +kernel) )) scalar036_02)

theorem coefficient_0901_0798 :
    rowColumnCheck integerGrams directData pair0901 798 = true :=
  row_decoded_column integerGrams directData pair0901 pair0798 798 pair_query0798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0798 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0901 pair0798 15 16 13 18 0 0 0 0 0 pair_query0901.permutations pair_query0798.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0901 pair0798 901 798 194 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0798 holo_map194 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    13 18 16 136 1 33 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query1222 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 18 13 16 74 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1023 ordered_query0887 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 13 18 15 74 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1085 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 18 13 15 136 1 4 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1090 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) )) scalar065_10)

theorem coefficient_0901_0850 :
    rowColumnCheck integerGrams directData pair0901 850 = true :=
  row_decoded_column integerGrams directData pair0901 pair0850 850 pair_query0850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0850 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0901 pair0850 15 16 14 17 0 0 0 0 0 pair_query0901.permutations pair_query0850.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0901 pair0850 901 850 194 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0901 pair_query0850 holo_map194 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 17 16 8 1 33 14 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query1155 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1334 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 17 14 16 202 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1022 ordered_query0954 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 14 17 15 202 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1086 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 17 14 15 8 1 4 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1089 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0183 (by decide +kernel) )) scalar065_10)

theorem coefficient_0901_0901 :
    rowColumnCheck integerGrams directData pair0901 901 = true :=
  row_decoded_column integerGrams directData pair0901 pair0901 901 pair_query0901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair0901 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0901 pair0901 15 16 15 16 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0901.permutations
    pair_query0901.permutations (row_hnum_of_cached_queries integerGrams directData pair0901 pair0901 901 901 194 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0901
    pair_query0901 holo_map194 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 16 16 0 0 15 16 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1020 ordered_query1088 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1021 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 16 15 16 194 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1021 ordered_query1021 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 15 16 15 194 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1087 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16
    16 15 15 0 0 16 15 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1088 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1087 (by decide +kernel) )) scalar036_03)

theorem coefficient_0901_1427 :
    rowColumnCheck integerGrams directData pair0901 1427 = true :=
  row_decoded_column integerGrams directData pair0901 pair1427 1427 pair_query1427.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair1427 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0901 pair1427 15 16 26 36 0 0 0 0 0 pair_query0901.permutations pair_query1427.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0901 pair1427 901 1427 194 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0901 pair_query1427 holo_map194 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26
    36 16 98 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1031 ordered_query2428 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 36 26 16 160 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1041 ordered_query1758 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 26 36 15 160 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1098 ordered_query2427
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 36 26 15 98 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1108 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0901_1541 :
    rowColumnCheck integerGrams directData pair0901 1541 = true :=
  row_decoded_column integerGrams directData pair0901 pair1541 1541 pair_query1541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0901 pair1541 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0901 pair1541 15 16 29 33 0 0 0 0 0 pair_query0901.permutations pair_query1541.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0901 pair1541 901 1541 194 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0901 pair_query1541 holo_map194 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29
    33 16 162 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1034 ordered_query2227 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 33 29 16 96 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1038 ordered_query1959 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 29 33 15 96 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1101 ordered_query2226
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 33 29 15 162 2 20 13 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query1105 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0902_0153 :
    rowColumnCheck integerGrams directData pair0902 153 = true :=
  row_decoded_column integerGrams directData pair0902 pair0153 153 pair_query0153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0153 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0902 pair0153 15 17 2 22 0 0 0 0 0 pair_query0902.permutations pair_query0153.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0902 pair0153 902 153 202 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0153 holo_map202 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2
    22 17 72 2 19 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query1491 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 22 2 17 130 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1027 ordered_query0151 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 2 22 15 130 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1141 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 22 2 15 72 2 2 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1161 ordered_query0149 mixed_map072
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) )) scalar065_10)

theorem coefficient_0902_0402 :
    rowColumnCheck integerGrams directData pair0902 402 = true :=
  row_decoded_column integerGrams directData pair0902 pair0402 402 pair_query0402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0402 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0902
    pair0402 15 17 6 21 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0902.permutations pair_query0402.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0902 pair0402 902 402 202 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0402
    holo_map202 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 21 17 76 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1011 ordered_query1424 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    21 6 17 134 3 6 3 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1026 ordered_query0419 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 6 21 15 134 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1145
    ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 21 6 15 76 2 2 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1160 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0902_0635 :
    rowColumnCheck integerGrams directData pair0902 635 = true :=
  row_decoded_column integerGrams directData pair0902 pair0635 635 pair_query0635.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0635 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0902 pair0635 15 17 10 20 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0902.permutations
    pair_query0635.permutations (row_hnum_of_cached_queries integerGrams directData pair0902 pair0635 902 635 202 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0902
    pair_query0635 holo_map202 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 20 17 12 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query1357 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    20 10 17 198 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1025 ordered_query0687 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 10 20 15 198 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1149 ordered_query1355 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17
    20 10 15 12 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1159 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) )) scalar056_02)

theorem coefficient_0902_0744 :
    rowColumnCheck integerGrams directData pair0902 744 = true :=
  row_decoded_column integerGrams directData pair0902 pair0744 744 pair_query0744.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0744 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0902 pair0744 15 17 12 18 0 0 0 0 0 pair_query0902.permutations pair_query0744.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0902 pair0744 902 744 202 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0744 holo_map202 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    12 18 17 128 1 13 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query1223 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 18 12 17 74 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1023 ordered_query0821 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 12 18 15 74 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1151 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 18 12 15 128 1 34 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1157 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1363 (by decide +kernel) )) scalar065_10)

theorem coefficient_0902_0799 :
    rowColumnCheck integerGrams directData pair0902 799 = true :=
  row_decoded_column integerGrams directData pair0902 pair0799 799 pair_query0799.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0799 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0902
    pair0799 15 17 13 19 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0902.permutations pair_query0799.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0902 pair0799 902 799 202 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0799
    holo_map202 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 19 17 136 1 33 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1018 ordered_query1290 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    19 13 17 66 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1024 ordered_query0888 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 13 19 15 66 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1152
    ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 19 13 15 136 1 24 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1158 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0983
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0902_0849 :
    rowColumnCheck integerGrams directData pair0902 849 = true :=
  row_decoded_column integerGrams directData pair0902 pair0849 849 pair_query0849.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0849 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0902 pair0849 15 17 14 16 0 0 0 0 0 pair_query0902.permutations pair_query0849.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0902 pair0849 902 849 202 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0849 holo_map202 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 16 17 8 1 33 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query1089 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 16 14 17 194 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query0955 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 14 16 15 194 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1153 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 16 14 15 8 1 14 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1155 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )) scalar065_10)

theorem coefficient_0902_0902 :
    rowColumnCheck integerGrams directData pair0902 902 = true :=
  row_decoded_column integerGrams directData pair0902 pair0902 902 pair_query0902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair0902 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0902
    pair0902 15 17 15 17 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0902.permutations pair_query0902.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0902 pair0902 902 902 202 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0902 pair_query0902 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 17 17 0 0 15 17 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query1156 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17
    15 17 202 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1022 ordered_query1022 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 15 17 15 202 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1154
    ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 17 15 15 0 0 17 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1156 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1154 (by decide +kernel) )) scalar056_13)

theorem coefficient_0902_1386 :
    rowColumnCheck integerGrams directData pair0902 1386 = true :=
  row_decoded_column integerGrams directData pair0902 pair1386 1386 pair_query1386.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair1386 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0902 pair1386 15 17 25 36 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0902.permutations
    pair_query1386.permutations (row_hnum_of_cached_queries integerGrams directData pair0902 pair1386 902 1386 202 3 4 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0902
    pair_query1386 holo_map202 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 36 17 106 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1030 ordered_query2429 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    36 25 17 160 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1041 ordered_query1692 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 25 36 15 160 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1164 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 17 36 25 15 106 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1175 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0902_1540 :
    rowColumnCheck integerGrams directData pair0902 1540 = true :=
  row_decoded_column integerGrams directData pair0902 pair1540 1540 pair_query1540.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0902 pair1540 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0902
    pair1540 15 17 29 32 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0902.permutations pair_query1540.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0902 pair1540 902 1540 202 3 4 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0902 pair_query1540 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 32 17 162 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1034 ordered_query2161 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 29 17 104 3 4 15 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1037 ordered_query1960 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 29 32 15 104 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1168 ordered_query2159
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 17 32 29 15 162 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1171 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0903_0088 :
    rowColumnCheck integerGrams directData pair0903 88 = true :=
  row_decoded_column integerGrams directData pair0903 pair0088 88 pair_query0088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair0088 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0903 pair0088 15 18 1 22 0 0 0 0 0 pair_query0903.permutations pair_query0088.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0903 pair0088 903 88 74 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0903 pair_query0088 holo_map074 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 22
    18 200 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query1492 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 22 1 18 130 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1027 ordered_query0085 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 1 22 15 130 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1207 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 22 1 15 200 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1228 ordered_query0082 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) )) scalar065_10)

theorem coefficient_0903_0341 :
    rowColumnCheck integerGrams directData pair0903 341 = true :=
  row_decoded_column integerGrams directData pair0903 pair0341 341 pair_query0341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair0341 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0903 pair0341 15 18 5 21 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0903.permutations
    pair_query0341.permutations (row_hnum_of_cached_queries integerGrams directData pair0903 pair0341 903 341 74 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0903
    pair_query0341 holo_map074 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 21 18 204 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query1425 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    21 5 18 134 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1026 ordered_query0353 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 5 21 15 134 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1211
    ordered_query1422 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 21 5 15 204 2 2 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1227 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0903_0578 :
    rowColumnCheck integerGrams directData pair0903 578 = true :=
  row_decoded_column integerGrams directData pair0903 pair0578 578 pair_query0578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair0578 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0903
    pair0578 15 18 9 20 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0903.permutations pair_query0578.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0903 pair0578 903 578 74 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0903 pair_query0578 holo_map074
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 20 18 140 2 27 11 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1014 ordered_query1358 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 20 9 18 198 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1025 ordered_query0621 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 9 20 15 198 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1215 ordered_query1355
    mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 20 9 15 140 2 2 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1226 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) )) scalar056_06)

theorem coefficient_0903_0743 :
    rowColumnCheck integerGrams directData pair0903 743 = true :=
  row_decoded_column integerGrams directData pair0903 pair0743 743 pair_query0743.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair0743 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0903 pair0743 15 18 12 17 0 0 0 0 0 pair_query0903.permutations pair_query0743.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0903 pair0743 903 743 74 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0903 pair_query0743 holo_map074 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 17
    18 128 1 13 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query1157 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 17 12 18 202 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1022 ordered_query0822 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 12 17 15 202 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1218 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 17 12 15 128 1 24 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1223 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) )) scalar065_10)

theorem coefficient_0903_0796 :
    rowColumnCheck integerGrams directData pair0903 796 = true :=
  row_decoded_column integerGrams directData pair0903 pair0796 796 pair_query0796.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0903 pair0796 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0903 pair0796 15 18 13 16 0 0 0 0 0 pair_query0903.permutations pair_query0796.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0903 pair0796 903 796 74 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0903 pair_query0796 holo_map074 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 16
    18 136 1 33 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query1090 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 16 13 18 194 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query0889 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 13 16 15 194 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1219 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 18 16 13 15 136 1 14 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1222 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
