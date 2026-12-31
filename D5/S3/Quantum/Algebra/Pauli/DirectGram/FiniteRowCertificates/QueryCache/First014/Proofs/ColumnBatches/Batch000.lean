/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch000.coefficient_0847_0000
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0847_0000 :
    rowColumnCheck integerGrams directData pair0847 0 = true :=
  row_decoded_column integerGrams directData pair0847 pair0000 0 pair_query0000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0000 23865452385123749400000000000 0 1 (13135302069803622023860130040 +
    (-37000754454927371423860130040)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0000 14 14 0 0 13135302069803622023860130040 (-37000754454927371423860130040)
    pair_query0847.permutations pair_query0000.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0000 847 0 0 0 14 0 67 1 1 13135302069803622023860130040 13135302069803622023860130040 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query0000 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0938 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 0 14 200 2 17 0 28 1 1
    (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2 ordered_query0938 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0476
    (by decide +kernel) )) scalar065_00)

theorem coefficient_0847_0067 :
    rowColumnCheck integerGrams directData pair0847 67 = true :=
  row_decoded_column integerGrams directData pair0847 pair0067 67 pair_query0067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0067 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0067 14 14 1 1 4303256926187669454648550998 19562195458936079945351449002
    pair_query0847.permutations pair_query0067.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0067 847 67 0 0 14 1 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query0067 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0939 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 1 14 192 2 18 9 28 (-1) (-1)
    19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0513
    (by decide +kernel) )) scalar065_03)

theorem coefficient_0847_0133 :
    rowColumnCheck integerGrams directData pair0847 133 = true :=
  row_decoded_column integerGrams directData pair0847 pair0133 133 pair_query0133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0133 23865452385123749400000000000 0 1 ((-16854584232044305223091208440) +
    (-7010868153079444176908791560)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0133 14 14 2 2 (-16854584232044305223091208440) (-7010868153079444176908791560)
    pair_query0847.permutations pair_query0133.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0133 847 133 0 0 14 2 67 1 1 (-16854584232044305223091208440) (-16854584232044305223091208440) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0133 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0940 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 2 14 64 1
    12 2 40 1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1 ordered_query0940 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0482
    (by decide +kernel) )) scalar065_05)

theorem coefficient_0847_0198 :
    rowColumnCheck integerGrams directData pair0847 198 = true :=
  row_decoded_column integerGrams directData pair0847 pair0198 198 pair_query0198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0198 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0198 14 14 3 3 4303256926187669454648550998 19562195458936079945351449002
    pair_query0847.permutations pair_query0198.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0198 847 198 0 0 14 3 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query0198 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0941 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3 3 14 72 2 18 9 28 1 1
    19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query0941 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0513
    (by decide +kernel) )) scalar065_03)

theorem coefficient_0847_0262 :
    rowColumnCheck integerGrams directData pair0847 262 = true :=
  row_decoded_column integerGrams directData pair0847 pair0262 262 pair_query0262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0262 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0262 14 14 4 4 4303256926187669454648550998 19562195458936079945351449002
    pair_query0847.permutations pair_query0262.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0262 847 262 0 0 14 4 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query0262 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0942 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 4 14 204 2 25 20 28 (-1) (-1)
    19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query0942 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0720
    (by decide +kernel) )) scalar065_03)

theorem coefficient_0847_0325 :
    rowColumnCheck integerGrams directData pair0847 325 = true :=
  row_decoded_column integerGrams directData pair0847 pair0325 325 pair_query0325.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0325 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0325 14 14 5 5 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query0847.permutations pair_query0325.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0325 847 325 0 0 14 5 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0325 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0943 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 5 14 196 2
    26 23 28 1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query0943 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0751 (by decide +kernel) )) scalar065_07)

theorem coefficient_0847_0387 :
    rowColumnCheck integerGrams directData pair0847 387 = true :=
  row_decoded_column integerGrams directData pair0847 pair0387 387 pair_query0387.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0387 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0387 14 14 6 6 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query0847.permutations pair_query0387.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0387 847 387 0 0 14 6 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0387 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0944 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 6 14 68 1
    32 22 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query0944 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1302 (by decide +kernel) )) scalar065_08)

theorem coefficient_0847_0448 :
    rowColumnCheck integerGrams directData pair0847 448 = true :=
  row_decoded_column integerGrams directData pair0847 pair0448 448 pair_query0448.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0448 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0448 14 14 7 7 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query0847.permutations pair_query0448.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0448 847 448 0 0 14 7 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0448 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0945 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 7 14 76 2
    26 23 28 (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query0945 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0751 (by decide +kernel) )) scalar065_07)

theorem coefficient_0847_0508 :
    rowColumnCheck integerGrams directData pair0847 508 = true :=
  row_decoded_column integerGrams directData pair0847 pair0508 508 pair_query0508.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0508 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0508 14 14 8 8 4303256926187669454648550998 19562195458936079945351449002
    pair_query0847.permutations pair_query0508.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0508 847 508 0 0 14 8 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query0508 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0946 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 8 14 140 2 25 20 28 1 1
    19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query0946 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0720
    (by decide +kernel) )) scalar065_03)

theorem coefficient_0847_0567 :
    rowColumnCheck integerGrams directData pair0847 567 = true :=
  row_decoded_column integerGrams directData pair0847 pair0567 567 pair_query0567.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0567 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0567 14 14 9 9 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query0847.permutations pair_query0567.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0567 847 567 0 0 14 9 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0567 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0947 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 9 14 132 2
    26 23 28 (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query0947 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0751 (by decide +kernel) )) scalar065_07)

theorem coefficient_0847_0625 :
    rowColumnCheck integerGrams directData pair0847 625 = true :=
  row_decoded_column integerGrams directData pair0847 pair0625 625 pair_query0625.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0625 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0625 14 14 10 10 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query0847.permutations pair_query0625.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0625 847 625 0 0 14 10 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0625 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0948 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 10 14 4 1
    32 22 40 1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query0948 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1302 (by decide +kernel) )) scalar065_08)

theorem coefficient_0847_0682 :
    rowColumnCheck integerGrams directData pair0847 682 = true :=
  row_decoded_column integerGrams directData pair0847 pair0682 682 pair_query0682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0682 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0682 14 14 11 11 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query0847.permutations pair_query0682.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0682 847 682 0 0 14 11 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0682 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0949 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 11 14 12
    2 26 23 28 1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query0949 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0751 (by decide +kernel) )) scalar065_07)

theorem coefficient_0847_0738 :
    rowColumnCheck integerGrams directData pair0847 738 = true :=
  row_decoded_column integerGrams directData pair0847 pair0738 738 pair_query0738.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0738 23865452385123749400000000000 0 1 ((-16854584232044305223091208440) +
    (-7010868153079444176908791560)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0738 14 14 12 12 (-16854584232044305223091208440) (-7010868153079444176908791560)
    pair_query0847.permutations pair_query0738.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0738 847 738 0 0 14 12 67 1 1 (-16854584232044305223091208440) (-16854584232044305223091208440) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0738 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0950 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 12 14 136
    1 13 3 40 1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1 ordered_query0950 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0523 (by decide +kernel) )) scalar065_05)

theorem coefficient_0847_0793 :
    rowColumnCheck integerGrams directData pair0847 793 = true :=
  row_decoded_column integerGrams directData pair0847 pair0793 793 pair_query0793.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0793 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0793 14 14 13 13 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query0847.permutations pair_query0793.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0793 847 793 0 0 14 13 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0793 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0951 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 13 14 128
    1 23 33 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query0951 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0953 (by decide +kernel) )) scalar065_08)

theorem coefficient_0847_0847 :
    rowColumnCheck integerGrams directData pair0847 847 = true :=
  row_decoded_column integerGrams directData pair0847 pair0847 847 pair_query0847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0847 23865452385123749400000000000 8 1 (128695636848020381690104523970 +
    38362529847845864109895476030) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0847 14 14 14 14 128695636848020381690104523970 38362529847845864109895476030
    pair_query0847.permutations pair_query0847.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0847 847 847 0 0 14 14 67 1 1 128695636848020381690104523970 128695636848020381690104523970 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0847 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0952 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 14 14 0 0
    14 14 67 1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0 ordered_query0952 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_0952 (by decide +kernel) )) scalar065_09)

theorem coefficient_0847_0900 :
    rowColumnCheck integerGrams directData pair0847 900 = true :=
  row_decoded_column integerGrams directData pair0847 pair0900 900 pair_query0900.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0900 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0900 14 14 15 15 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query0847.permutations pair_query0900.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0900 847 900 0 0 14 15 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0900 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0953 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 15 14 8 1
    23 33 40 1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query0953 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0953 (by decide +kernel) )) scalar065_08)

theorem coefficient_0847_0952 :
    rowColumnCheck integerGrams directData pair0847 952 = true :=
  row_decoded_column integerGrams directData pair0847 pair0952 952 pair_query0952.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair0952 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair0952 14 14 16 16 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0847.permutations pair_query0952.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair0952 847 952 0 0 14 16 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query0952 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0954 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 16 16 14 202
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query0954 ordered_query1086 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0847_1003 :
    rowColumnCheck integerGrams directData pair0847 1003 = true :=
  row_decoded_column integerGrams directData pair0847 pair1003 1003 pair_query1003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1003 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1003 14 14 17 17 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1003.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1003 847 1003 0 0 14 17 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1003 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0955 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 17 17 14 194 3 3 10 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0955 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1053 :
    rowColumnCheck integerGrams directData pair0847 1053 = true :=
  row_decoded_column integerGrams directData pair0847 pair1053 1053 pair_query1053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1053 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1053 14 14 18 18 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query1053.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1053 847 1053 0 0 14 18 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1053 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0956 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 18 14 66
    2 3 12 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0956 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0096 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_1102 :
    rowColumnCheck integerGrams directData pair0847 1102 = true :=
  row_decoded_column integerGrams directData pair0847 pair1102 1102 pair_query1102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1102 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1102 14 14 19 19 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1102.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1102 847 1102 0 0 14 19 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1102 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0957 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 19 14 74 3 3 10 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0957 ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1150 :
    rowColumnCheck integerGrams directData pair0847 1150 = true :=
  row_decoded_column integerGrams directData pair0847 pair1150 1150 pair_query1150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1150 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1150 14 14 20 20 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1150.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1150 847 1150 0 0 14 20 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1150 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0958 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 20 14 206 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0958 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1197 :
    rowColumnCheck integerGrams directData pair0847 1197 = true :=
  row_decoded_column integerGrams directData pair0847 pair1197 1197 pair_query1197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1197 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1197 14 14 21 21 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1197.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1197 847 1197 0 0 14 21 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1197 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0959 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 21 14 142 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0959 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1243 :
    rowColumnCheck integerGrams directData pair0847 1243 = true :=
  row_decoded_column integerGrams directData pair0847 pair1243 1243 pair_query1243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1243 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1243 14 14 22 22 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query1243.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1243 847 1243 0 0 14 22 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1243 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0960 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 22 14 138
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0960 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_1288 :
    rowColumnCheck integerGrams directData pair0847 1288 = true :=
  row_decoded_column integerGrams directData pair0847 pair1288 1288 pair_query1288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1288 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1288 14 14 23 23 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0847.permutations pair_query1288.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1288 847 1288 0 0 14 23 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1288 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0961 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 23 23 14 234
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query0961 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0847_1332 :
    rowColumnCheck integerGrams directData pair0847 1332 = true :=
  row_decoded_column integerGrams directData pair0847 pair1332 1332 pair_query1332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1332 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1332 14 14 24 24 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1332.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1332 847 1332 0 0 14 24 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1332 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0962 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 24 24 14 226 3 3 10 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0962 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1375 :
    rowColumnCheck integerGrams directData pair0847 1375 = true :=
  row_decoded_column integerGrams directData pair0847 pair1375 1375 pair_query1375.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1375 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1375 14 14 25 25 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query1375.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1375 847 1375 0 0 14 25 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1375 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0963 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 25 14 98
    2 3 12 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0963 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0096 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_1417 :
    rowColumnCheck integerGrams directData pair0847 1417 = true :=
  row_decoded_column integerGrams directData pair0847 pair1417 1417 pair_query1417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1417 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1417 14 14 26 26 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1417.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1417 847 1417 0 0 14 26 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1417 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0964 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 26 26 14 106 3 3 10 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0964 ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1458 :
    rowColumnCheck integerGrams directData pair0847 1458 = true :=
  row_decoded_column integerGrams directData pair0847 pair1458 1458 pair_query1458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1458 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1458 14 14 27 27 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1458.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1458 847 1458 0 0 14 27 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1458 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0965 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 27 27 14 238 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0965 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1498 :
    rowColumnCheck integerGrams directData pair0847 1498 = true :=
  row_decoded_column integerGrams directData pair0847 pair1498 1498 pair_query1498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1498 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1498 14 14 28 28 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1498.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1498 847 1498 0 0 14 28 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1498 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0966 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 28 28 14 174 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0966 ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1537 :
    rowColumnCheck integerGrams directData pair0847 1537 = true :=
  row_decoded_column integerGrams directData pair0847 pair1537 1537 pair_query1537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1537 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1537 14 14 29 29 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query1537.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1537 847 1537 0 0 14 29 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1537 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0967 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 29 29 14 170
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0967 ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_1575 :
    rowColumnCheck integerGrams directData pair0847 1575 = true :=
  row_decoded_column integerGrams directData pair0847 pair1575 1575 pair_query1575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1575 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1575 14 14 30 30 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0847.permutations pair_query1575.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1575 847 1575 0 0 14 30 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1575 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0968 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 30 30 14 232
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query0968 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0847_1612 :
    rowColumnCheck integerGrams directData pair0847 1612 = true :=
  row_decoded_column integerGrams directData pair0847 pair1612 1612 pair_query1612.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1612 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1612 14 14 31 31 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1612.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1612 847 1612 0 0 14 31 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1612 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0969 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 31 31 14 224 3 3 10 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0969 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1648 :
    rowColumnCheck integerGrams directData pair0847 1648 = true :=
  row_decoded_column integerGrams directData pair0847 pair1648 1648 pair_query1648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1648 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1648 14 14 32 32 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query1648.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1648 847 1648 0 0 14 32 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1648 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0970 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 32 14 96
    2 3 12 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0970 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0096 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_1683 :
    rowColumnCheck integerGrams directData pair0847 1683 = true :=
  row_decoded_column integerGrams directData pair0847 pair1683 1683 pair_query1683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1683 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1683 14 14 33 33 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1683.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1683 847 1683 0 0 14 33 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1683 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0971 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 33 33 14 104 3 3 10 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0971 ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1717 :
    rowColumnCheck integerGrams directData pair0847 1717 = true :=
  row_decoded_column integerGrams directData pair0847 pair1717 1717 pair_query1717.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1717 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1717 14 14 34 34 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1717.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1717 847 1717 0 0 14 34 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1717 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0972 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 34 34 14 236 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0972 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1750 :
    rowColumnCheck integerGrams directData pair0847 1750 = true :=
  row_decoded_column integerGrams directData pair0847 pair1750 1750 pair_query1750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1750 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1750 14 14 35 35 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1750.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1750 847 1750 0 0 14 35 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1750 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0973 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 35 14 172 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0973 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1782 :
    rowColumnCheck integerGrams directData pair0847 1782 = true :=
  row_decoded_column integerGrams directData pair0847 pair1782 1782 pair_query1782.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1782 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1782 14 14 36 36 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query1782.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1782 847 1782 0 0 14 36 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1782 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0974 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 36 14 168
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0974 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_1813 :
    rowColumnCheck integerGrams directData pair0847 1813 = true :=
  row_decoded_column integerGrams directData pair0847 pair1813 1813 pair_query1813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1813 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1813 14 14 37 37 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0847.permutations pair_query1813.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1813 847 1813 0 0 14 37 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1813 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0975 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 37 37 14 201
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query0975 ordered_query2493 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0847_1843 :
    rowColumnCheck integerGrams directData pair0847 1843 = true :=
  row_decoded_column integerGrams directData pair0847 pair1843 1843 pair_query1843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1843 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1843 14 14 38 38 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1843.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1843 847 1843 0 0 14 38 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1843 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0976 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 38 38 14 193 3 3 10 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0976 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1872 :
    rowColumnCheck integerGrams directData pair0847 1872 = true :=
  row_decoded_column integerGrams directData pair0847 pair1872 1872 pair_query1872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1872 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1872 14 14 39 39 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query1872.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1872 847 1872 0 0 14 39 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1872 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0977 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 39 14 65
    2 3 12 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0977 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0096 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_1900 :
    rowColumnCheck integerGrams directData pair0847 1900 = true :=
  row_decoded_column integerGrams directData pair0847 pair1900 1900 pair_query1900.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1900 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1900 14 14 40 40 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1900.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1900 847 1900 0 0 14 40 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1900 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0978 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 40 40 14 73 3 3 10 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0978 ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1927 :
    rowColumnCheck integerGrams directData pair0847 1927 = true :=
  row_decoded_column integerGrams directData pair0847 pair1927 1927 pair_query1927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1927 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1927 14 14 41 41 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1927.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1927 847 1927 0 0 14 41 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1927 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0979 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 41 41 14 205 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0979 ordered_query2761 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1953 :
    rowColumnCheck integerGrams directData pair0847 1953 = true :=
  row_decoded_column integerGrams directData pair0847 pair1953 1953 pair_query1953.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1953 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1953 14 14 42 42 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query1953.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1953 847 1953 0 0 14 42 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query1953 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0980 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 42 42 14 141 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0980 ordered_query2828 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_1978 :
    rowColumnCheck integerGrams directData pair0847 1978 = true :=
  row_decoded_column integerGrams directData pair0847 pair1978 1978 pair_query1978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair1978 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair1978 14 14 43 43 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query1978.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair1978 847 1978 0 0 14 43 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query1978 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0981 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 43 14 137
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0981 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_2002 :
    rowColumnCheck integerGrams directData pair0847 2002 = true :=
  row_decoded_column integerGrams directData pair0847 pair2002 2002 pair_query2002.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2002 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2002 14 14 44 44 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2002.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2002 847 2002 0 0 14 44 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2002 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0982 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 44 44 14 203
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query0982 ordered_query2962 mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0847_2025 :
    rowColumnCheck integerGrams directData pair0847 2025 = true :=
  row_decoded_column integerGrams directData pair0847 pair2025 2025 pair_query2025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2025 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2025 14 14 45 45 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2025.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2025 847 2025 0 0 14 45 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2025 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0983 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 45 45 14 235
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query0983 ordered_query3029 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0847_2047 :
    rowColumnCheck integerGrams directData pair0847 2047 = true :=
  row_decoded_column integerGrams directData pair0847 pair2047 2047 pair_query2047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2047 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2047 14 14 46 46 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2047.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2047 847 2047 0 0 14 46 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2047 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0984 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 46 46 14 233
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query0984 ordered_query3096 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0847_2068 :
    rowColumnCheck integerGrams directData pair0847 2068 = true :=
  row_decoded_column integerGrams directData pair0847 pair2068 2068 pair_query2068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2068 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2068 14 14 47 47 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0847.permutations pair_query2068.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2068 847 2068 0 0 14 47 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2068 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0985 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 47 47 14 217
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query0985 ordered_query3163 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0847_2088 :
    rowColumnCheck integerGrams directData pair0847 2088 = true :=
  row_decoded_column integerGrams directData pair0847 pair2088 2088 pair_query2088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2088 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2088 14 14 48 48 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query2088.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2088 847 2088 0 0 14 48 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query2088 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0986 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 48 48 14 209 3 3 10 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0986 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_2107 :
    rowColumnCheck integerGrams directData pair0847 2107 = true :=
  row_decoded_column integerGrams directData pair0847 pair2107 2107 pair_query2107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2107 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2107 14 14 49 49 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query2107.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2107 847 2107 0 0 14 49 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2107 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0987 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 49 14 81
    2 3 12 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0987 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0096 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_2125 :
    rowColumnCheck integerGrams directData pair0847 2125 = true :=
  row_decoded_column integerGrams directData pair0847 pair2125 2125 pair_query2125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2125 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2125 14 14 50 50 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query2125.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2125 847 2125 0 0 14 50 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query2125 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0988 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 50 50 14 89 3 3 10 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0988 ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_2142 :
    rowColumnCheck integerGrams directData pair0847 2142 = true :=
  row_decoded_column integerGrams directData pair0847 pair2142 2142 pair_query2142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2142 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2142 14 14 51 51 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query2142.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2142 847 2142 0 0 14 51 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query2142 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0989 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 51 51 14 221 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0989 ordered_query3431 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_2158 :
    rowColumnCheck integerGrams directData pair0847 2158 = true :=
  row_decoded_column integerGrams directData pair0847 pair2158 2158 pair_query2158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2158 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2158 14 14 52 52 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query2158.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2158 847 2158 0 0 14 52 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query2158 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0990 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 52 52 14 157 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0990 ordered_query3498 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_2173 :
    rowColumnCheck integerGrams directData pair0847 2173 = true :=
  row_decoded_column integerGrams directData pair0847 pair2173 2173 pair_query2173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2173 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2173 14 14 53 53 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query2173.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2173 847 2173 0 0 14 53 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2173 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0991 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 53 14 153
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0991 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_2187 :
    rowColumnCheck integerGrams directData pair0847 2187 = true :=
  row_decoded_column integerGrams directData pair0847 pair2187 2187 pair_query2187.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2187 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2187 14 14 54 54 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2187.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2187 847 2187 0 0 14 54 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2187 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0992 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 54 54 14 219
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query0992 ordered_query3632 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0847_2200 :
    rowColumnCheck integerGrams directData pair0847 2200 = true :=
  row_decoded_column integerGrams directData pair0847 pair2200 2200 pair_query2200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2200 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2200 14 14 55 55 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2200.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2200 847 2200 0 0 14 55 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2200 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0993 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 55 55 14 251
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query0993 ordered_query3699 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0847_2212 :
    rowColumnCheck integerGrams directData pair0847 2212 = true :=
  row_decoded_column integerGrams directData pair0847 pair2212 2212 pair_query2212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2212 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2212 14 14 56 56 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2212.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2212 847 2212 0 0 14 56 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2212 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0994 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 56 56 14 249
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query0994 ordered_query3766 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0847_2223 :
    rowColumnCheck integerGrams directData pair0847 2223 = true :=
  row_decoded_column integerGrams directData pair0847 pair2223 2223 pair_query2223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2223 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2223 14 14 57 57 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query0847.permutations pair_query2223.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2223 847 2223 0 0 14 57 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2223 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0995 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 57 57 14 216
    3 2 7 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query0995 ordered_query3833 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0043
    (by decide +kernel) )) scalar065_01)

theorem coefficient_0847_2233 :
    rowColumnCheck integerGrams directData pair0847 2233 = true :=
  row_decoded_column integerGrams directData pair0847 pair2233 2233 pair_query2233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2233 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2233 14 14 58 58 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query2233.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2233 847 2233 0 0 14 58 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query2233 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0996 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 58 58 14 208 3 3 10 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0996 ordered_query3900 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_2242 :
    rowColumnCheck integerGrams directData pair0847 2242 = true :=
  row_decoded_column integerGrams directData pair0847 pair2242 2242 pair_query2242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2242 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2242 14 14 59 59 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query2242.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2242 847 2242 0 0 14 59 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2242 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0997 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 59 14 80
    2 3 12 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query0997 ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0096 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_2250 :
    rowColumnCheck integerGrams directData pair0847 2250 = true :=
  row_decoded_column integerGrams directData pair0847 pair2250 2250 pair_query2250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2250 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2250 14 14 60 60 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query2250.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2250 847 2250 0 0 14 60 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query2250 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0998 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 60 60 14 88 3 3 10 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0998 ordered_query4034 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0064
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_2257 :
    rowColumnCheck integerGrams directData pair0847 2257 = true :=
  row_decoded_column integerGrams directData pair0847 pair2257 2257 pair_query2257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2257 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2257 14 14 61 61 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query2257.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2257 847 2257 0 0 14 61 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query2257 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_0999 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 61 61 14 220 3 6 12 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query0999 ordered_query4101 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_2263 :
    rowColumnCheck integerGrams directData pair0847 2263 = true :=
  row_decoded_column integerGrams directData pair0847 pair2263 2263 pair_query2263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2263 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2263 14 14 62 62 234991000459037721666828060 23630461384664711678333171940
    pair_query0847.permutations pair_query2263.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2263 847 2263 0 0 14 62 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query0847 pair_query2263 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 62 62 14 156 3 6 12 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query1000 ordered_query4168 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0120
    (by decide +kernel) )) scalar065_04)

theorem coefficient_0847_2268 :
    rowColumnCheck integerGrams directData pair0847 2268 = true :=
  row_decoded_column integerGrams directData pair0847 pair2268 2268 pair_query2268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2268 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2268 14 14 63 63 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query0847.permutations pair_query2268.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2268 847 2268 0 0 14 63 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2268 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 63 63 14 152
    2 4 13 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query1001 ordered_query4235 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0125 (by decide +kernel) )) scalar065_06)

theorem coefficient_0847_2272 :
    rowColumnCheck integerGrams directData pair0847 2272 = true :=
  row_decoded_column integerGrams directData pair0847 pair2272 2272 pair_query2272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2272 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2272 14 14 64 64 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2272.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2272 847 2272 0 0 14 64 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2272 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 64 64 14 218
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1002 ordered_query4302 mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0847_2275 :
    rowColumnCheck integerGrams directData pair0847 2275 = true :=
  row_decoded_column integerGrams directData pair0847 pair2275 2275 pair_query2275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2275 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2275 14 14 65 65 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2275.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2275 847 2275 0 0 14 65 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2275 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 65 65 14 250
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1003 ordered_query4369 mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0005
    (by decide +kernel) )) scalar065_02)

theorem coefficient_0847_2277 :
    rowColumnCheck integerGrams directData pair0847 2277 = true :=
  row_decoded_column integerGrams directData pair0847 pair2277 2277 pair_query2277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0847 pair2277 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair0847 pair2277 14 14 66 66 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query0847.permutations pair_query2277.permutations (row_hnum_of_cached_queries integerGrams directData pair0847 pair2277 847 2277 0 0 14 66 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query0847 pair_query2277 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_1004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 66 66 14 248
    4 0 5 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query1004 ordered_query4436 First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0005 (by decide +kernel) )) scalar065_02)

theorem coefficient_0848_0001 :
    rowColumnCheck integerGrams directData pair0848 1 = true :=
  row_decoded_column integerGrams directData pair0848 pair0001 1 pair_query0001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0001 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair0001 14 15 0 1 0 0 0 0 0 pair_query0848.permutations pair_query0001.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair0001 848 1 8 1 13 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0001 holo_map008 holo_dim1 holo_nums1 entry_holo1_0260 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 1 15
    200 2 17 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0938 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0484 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 1 0 15 192 2 18 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0504
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 1 14 192 2 17 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1005 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 0 14 200 2 19 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query0014 mixed_map200
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0532 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_0134 :
    rowColumnCheck integerGrams directData pair0848 134 = true :=
  row_decoded_column integerGrams directData pair0848 pair0134 134 pair_query0134.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0134 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair0134 14 15 2 3 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query0848.permutations
    pair_query0134.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair0134 848 134 8 1 13 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query0134 holo_map008 holo_dim1 holo_nums1 entry_holo1_0270 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 3 15 64 1 12 3 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query0940 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    3 2 15 72 2 18 8 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query0941 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2 3 14 72 2 19 9 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1007
    ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0541 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 2 14 64 1 13 2 40 1 1
    (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1008 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0522
    (by decide +kernel) )) scalar065_11)

theorem coefficient_0848_0263 :
    rowColumnCheck integerGrams directData pair0848 263 = true :=
  row_decoded_column integerGrams directData pair0848 pair0263 263 pair_query0263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0263 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair0263 14 15 4 5 0 0 0 0 0 pair_query0848.permutations pair_query0263.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair0263 848 263 8 1 13 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0263 holo_map008 holo_dim1 holo_nums1 entry_holo1_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 5
    15 204 2 25 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 5 4 15 196 2 26 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0943 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0748 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 5 14 196 2 25 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0723 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 4 14 204 2 27 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1010 ordered_query0282 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_0388 :
    rowColumnCheck integerGrams directData pair0848 388 = true :=
  row_decoded_column integerGrams directData pair0848 pair0388 388 pair_query0388.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0388 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair0388 14 15 6 7 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0848.permutations
    pair_query0388.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair0388 848 388 8 1 13 11 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query0388 holo_map008 holo_dim1 holo_nums1 entry_holo1_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 7 15 68 1 32 23 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0944 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    7 6 15 76 2 26 22 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0945 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 7 14 76 2 27 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query1011 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0779 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    7 6 14 68 1 33 22 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1012 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1342 (by decide +kernel) )) scalar065_13)

theorem coefficient_0848_0509 :
    rowColumnCheck integerGrams directData pair0848 509 = true :=
  row_decoded_column integerGrams directData pair0848 pair0509 509 pair_query0509.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0509 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair0509 14 15 8 9 0 0 0 0 0 pair_query0848.permutations pair_query0509.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair0509 848 509 8 1 13 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0509 holo_map008 holo_dim1 holo_nums1 entry_holo1_0262 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8 9
    15 140 2 25 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0722 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 9 8 15 132 2 26 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0947 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0748 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8 9 14 132 2 25 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0723 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 8 14 140 2 27 20 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1014 ordered_query0550 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0776 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_0626 :
    rowColumnCheck integerGrams directData pair0848 626 = true :=
  row_decoded_column integerGrams directData pair0848 pair0626 626 pair_query0626.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0626 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair0626 14 15 10 11 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query0848.permutations
    pair_query0626.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair0626 848 626 8 1 13 12 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query0626 holo_map008 holo_dim1 holo_nums1 entry_holo1_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 11 15 4 1 32 23 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query0948 ordered_query0752 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    11 10 15 12 2 26 22 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query0949 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0750 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 11 14 12 2 27 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1015
    ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0779 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 11 10 14 4 1 33 22 40 1 1
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query1016 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1342
    (by decide +kernel) )) scalar065_13)

theorem coefficient_0848_0739 :
    rowColumnCheck integerGrams directData pair0848 739 = true :=
  row_decoded_column integerGrams directData pair0848 pair0739 739 pair_query0739.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0739 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair0739 14 15 12 13 0 0 0 0 0 pair_query0848.permutations pair_query0739.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair0739 848 739 8 1 13 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0739 holo_map008 holo_dim1 holo_nums1 entry_holo1_0263 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12
    13 15 136 1 13 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0543 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 13 12 15 128 1 23 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0923 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 13 14 128 1 13 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query0885 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0553 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 12 14 136 1 33 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1
    ordered_query1018 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1323 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_0848 :
    rowColumnCheck integerGrams directData pair0848 848 = true :=
  row_decoded_column integerGrams directData pair0848 pair0848 848 pair_query0848.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0848 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848
    pair0848 14 15 14 15 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query0848.permutations pair_query0848.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0848 pair0848 848 848 8 1 13 13 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0848 holo_map008 holo_dim1
    holo_nums1 entry_holo1_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 15 15 0 0 14 15 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0953 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 14 15 8 1 23 23 40
    1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query0953 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0943
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 15 14 8 1 33 33 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1019 ordered_query1019
    mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1353 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 14 14 0 0 15 14 67 1 1 21570821950889853441101492190
    21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query1020 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1019 (by decide +kernel) ))
    scalar065_14)

theorem coefficient_0848_0953 :
    rowColumnCheck integerGrams directData pair0848 953 = true :=
  row_decoded_column integerGrams directData pair0848 pair0953 953 pair_query0953.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair0953 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair0953 14 15 16 17 0 0 0 0 0 pair_query0848.permutations pair_query0953.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair0953 848 953 8 1 13 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query0953 holo_map008 holo_dim1 holo_nums1 entry_holo1_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 16
    17 15 202 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0954 ordered_query1154 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 17 16 15 194 3 3 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0955 ordered_query1087 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 16 17 14 194 3 2 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1021 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 17 16 14 202 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1022 ordered_query1086 mixed_map202
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_1054 :
    rowColumnCheck integerGrams directData pair0848 1054 = true :=
  row_decoded_column integerGrams directData pair0848 pair1054 1054 pair_query1054.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair1054 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair1054 14 15 18 19 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0848.permutations
    pair_query1054.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair1054 848 1054 8 1 13 14 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query1054 holo_map008 holo_dim1 holo_nums1 entry_holo1_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 19 15 66 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0956 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    19 18 15 74 3 3 9 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0957 ordered_query1221 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 18 19 14 74 3 4 10 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1023
    ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 18 14 66 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1024 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0848_1289 :
    rowColumnCheck integerGrams directData pair0848 1289 = true :=
  row_decoded_column integerGrams directData pair0848 pair1289 1289 pair_query1289.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair1289 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair1289 14 15 23 24 0 0 0 0 0 pair_query0848.permutations pair_query1289.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair1289 848 1289 8 1 13 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query1289 holo_map008 holo_dim1 holo_nums1 entry_holo1_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 23
    24 15 234 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query1623 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 24 23 15 226 3 3 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0962 ordered_query1556 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 23 24 14 226 3 2 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1028 ordered_query1622 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 24 23 14 234 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1029 ordered_query1555 mixed_map234
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_1376 :
    rowColumnCheck integerGrams directData pair0848 1376 = true :=
  row_decoded_column integerGrams directData pair0848 pair1376 1376 pair_query1376.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair1376 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair1376 14 15 25 26 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0848.permutations
    pair_query1376.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair1376 848 1376 8 1 13 15 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query1376 holo_map008 holo_dim1 holo_nums1 entry_holo1_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 26 15 98 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0963 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    26 25 15 106 3 3 9 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0964 ordered_query1690 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 25 26 14 106 3 4 10 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1030
    ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 25 14 98 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1031 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0848_1576 :
    rowColumnCheck integerGrams directData pair0848 1576 = true :=
  row_decoded_column integerGrams directData pair0848 pair1576 1576 pair_query1576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair1576 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair1576 14 15 30 31 0 0 0 0 0 pair_query0848.permutations pair_query1576.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair1576 848 1576 8 1 13 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query1576 holo_map008 holo_dim1 holo_nums1 entry_holo1_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 30
    31 15 232 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query2092 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 31 30 15 224 3 3 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0969 ordered_query2025 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 30 31 14 224 3 2 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1035 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 31 30 14 232 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1036 ordered_query2024 mixed_map232
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_1649 :
    rowColumnCheck integerGrams directData pair0848 1649 = true :=
  row_decoded_column integerGrams directData pair0848 pair1649 1649 pair_query1649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair1649 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair1649 14 15 32 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0848.permutations
    pair_query1649.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair1649 848 1649 8 1 13 16 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query1649 holo_map008 holo_dim1 holo_nums1 entry_holo1_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 33 15 96 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0970 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 33 32 15 104 3 3 9 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0971 ordered_query2159 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 32 33 14 104 3 4 10 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query1037 ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    33 32 14 96 2 4 12 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1038 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0124 (by decide +kernel) )) scalar065_12)

theorem coefficient_0848_1814 :
    rowColumnCheck integerGrams directData pair0848 1814 = true :=
  row_decoded_column integerGrams directData pair0848 pair1814 1814 pair_query1814.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair1814 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair1814 14 15 37 38 0 0 0 0 0 pair_query0848.permutations pair_query1814.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair1814 848 1814 8 1 13 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query1814 holo_map008 holo_dim1 holo_nums1 entry_holo1_0267 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 37
    38 15 201 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0975 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 38 37 15 193 3 3 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0976 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 37 38 14 193 3 2 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query2560 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 37 14 201 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1043 ordered_query2493 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_1873 :
    rowColumnCheck integerGrams directData pair0848 1873 = true :=
  row_decoded_column integerGrams directData pair0848 pair1873 1873 pair_query1873.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair1873 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair1873 14 15 39 40 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0848.permutations
    pair_query1873.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair1873 848 1873 8 1 13 17 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query1873 holo_map008 holo_dim1 holo_nums1 entry_holo1_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 40 15 65 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0977 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    40 39 15 73 3 3 9 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0978 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 40 14 73 3 4 10 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1044
    ordered_query2694 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 39 14 65 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1045 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0848_2069 :
    rowColumnCheck integerGrams directData pair0848 2069 = true :=
  row_decoded_column integerGrams directData pair0848 pair2069 2069 pair_query2069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair2069 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair2069 14 15 47 48 0 0 0 0 0 pair_query0848.permutations pair_query2069.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair2069 848 2069 8 1 13 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query2069 holo_map008 holo_dim1 holo_nums1 entry_holo1_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 47
    48 15 217 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0985 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 48 47 15 209 3 3 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0986 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 47 48 14 209 3 2 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query3230 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 48 47 14 217 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1053 ordered_query3163 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_2108 :
    rowColumnCheck integerGrams directData pair0848 2108 = true :=
  row_decoded_column integerGrams directData pair0848 pair2108 2108 pair_query2108.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair2108 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair2108 14 15 49 50 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0848.permutations
    pair_query2108.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair2108 848 2108 8 1 13 18 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query2108 holo_map008 holo_dim1 holo_nums1 entry_holo1_0278 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 50 15 81 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0987 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    50 49 15 89 3 3 9 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0988 ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 49 50 14 89 3 4 10 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1054
    ordered_query3364 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 49 14 81 2 4 12 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1055 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0124
    (by decide +kernel) )) scalar065_12)

theorem coefficient_0848_2224 :
    rowColumnCheck integerGrams directData pair0848 2224 = true :=
  row_decoded_column integerGrams directData pair0848 pair2224 2224 pair_query2224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair2224 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0848 pair2224 14 15 57 58 0 0 0 0 0 pair_query0848.permutations pair_query2224.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0848 pair2224 848 2224 8 1 13 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query0848 pair_query2224 holo_map008 holo_dim1 holo_nums1 entry_holo1_0269 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 57
    58 15 216 3 2 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0995 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0045 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 58 57 15 208 3 3 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0996 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 57 58 14 208 3 2 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query3900 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 57 14 216 3 4 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1063 ordered_query3833 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0079 (by decide +kernel) )) scalar065_10)

theorem coefficient_0848_2243 :
    rowColumnCheck integerGrams directData pair0848 2243 = true :=
  row_decoded_column integerGrams directData pair0848 pair2243 2243 pair_query2243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0848 pair2243 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0848 pair2243 14 15 59 60 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query0848.permutations
    pair_query2243.permutations (row_hnum_of_cached_queries integerGrams directData pair0848 pair2243 848 2243 8 1 13 19 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query0848
    pair_query2243 holo_map008 holo_dim1 holo_nums1 entry_holo1_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 60 15 80 2 3 13 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query0997 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0097 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 60 59 15 88 3 3 9 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query0998 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 60 14 88 3 4 10 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query1064 ordered_query4034 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    60 59 14 80 2 4 12 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1065 ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0124 (by decide +kernel) )) scalar065_12)

theorem coefficient_0849_0153 :
    rowColumnCheck integerGrams directData pair0849 153 = true :=
  row_decoded_column integerGrams directData pair0849 pair0153 153 pair_query0153.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0849 pair0153 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0849
    pair0153 14 16 2 22 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0849.permutations pair_query0153.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0849 pair0153 849 153 202 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0849 pair_query0153 holo_map202
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 22 16 64 1 12 14 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0940 ordered_query1490 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 2 16 138 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0960 ordered_query0150 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 16 2 22 14 138 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1074 ordered_query1488 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 22 2 14 64 1 4 2 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1094 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0162 (by decide +kernel) )) scalar036_02)

theorem coefficient_0849_0402 :
    rowColumnCheck integerGrams directData pair0849 402 = true :=
  row_decoded_column integerGrams directData pair0849 pair0402 402 pair_query0402.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0849 pair0402 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0849 pair0402 14 16 6 21 0 0 0 0 0 pair_query0849.permutations pair_query0402.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0849 pair0402 849 402 202 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0849 pair_query0402 holo_map202 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6
    21 16 68 1 32 14 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query1423 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1294 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 21 6 16 142 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0959 ordered_query0418 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 6 21 14 142 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1078 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 16 21 6 14 68 1 4 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1093 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0182 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
