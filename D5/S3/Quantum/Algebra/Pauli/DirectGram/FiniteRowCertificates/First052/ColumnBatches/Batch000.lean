/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/ColumnBatches/Batch000.coefficient_2158_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2158_0000 :
    rowColumnCheck integerGrams directData pair2158 0 = true :=
  row_decoded_column integerGrams directData pair2158 pair0000 0 pair_query0000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0000 23865452385123749400000000000 0 1 (13135302069803622023860130040 +
    (-37000754454927371423860130040)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0000 52 52 0 0 13135302069803622023860130040 (-37000754454927371423860130040)
    pair_query2158.permutations pair_query0000.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0000 2158 0 0 0 52 0 67 1 1 13135302069803622023860130040 13135302069803622023860130040 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0000 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3484 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 0 52 85 2
    17 0 28 1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2 ordered_query3484 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0476 (by decide +kernel) )) scalar065_00)

theorem coefficient_2158_0067 :
    rowColumnCheck integerGrams directData pair2158 67 = true :=
  row_decoded_column integerGrams directData pair2158 pair0067 67 pair_query0067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0067 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0067 52 52 1 1 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2158.permutations pair_query0067.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0067 2158 67 0 0 52 1 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0067 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 1 52 93 3
    11 0 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3485 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0198
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2158_0133 :
    rowColumnCheck integerGrams directData pair2158 133 = true :=
  row_decoded_column integerGrams directData pair2158 pair0133 133 pair_query0133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0133 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0133 52 52 2 2 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2158.permutations pair_query0133.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0133 2158 133 0 0 52 2 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0133 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 2 52 221 3
    11 0 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3486 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0198
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2158_0198 :
    rowColumnCheck integerGrams directData pair2158 198 = true :=
  row_decoded_column integerGrams directData pair2158 pair0198 198 pair_query0198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0198 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0198 52 52 3 3 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2158.permutations pair_query0198.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0198 2158 198 0 0 52 3 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0198 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 3 52 213 3
    11 0 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3487 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0198
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2158_0262 :
    rowColumnCheck integerGrams directData pair2158 262 = true :=
  row_decoded_column integerGrams directData pair2158 pair0262 262 pair_query0262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0262 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0262 52 52 4 4 4303256926187669454648550998 19562195458936079945351449002
    pair_query2158.permutations pair_query0262.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0262 2158 262 0 0 52 4 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0262 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 4 52 81 2
    18 9 28 (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query3488 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0513 (by decide +kernel) )) scalar065_03)

theorem coefficient_2158_0325 :
    rowColumnCheck integerGrams directData pair2158 325 = true :=
  row_decoded_column integerGrams directData pair2158 pair0325 325 pair_query0325.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0325 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0325 52 52 5 5 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query0325.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0325 2158 325 0 0 52 5 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2158 pair_query0325 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 5 52 89 3 12 6 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3489 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_0387 :
    rowColumnCheck integerGrams directData pair2158 387 = true :=
  row_decoded_column integerGrams directData pair2158 pair0387 387 pair_query0387.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0387 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0387 52 52 6 6 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query0387.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0387 2158 387 0 0 52 6 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2158 pair_query0387 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 6 52 217 3 12 6 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3490 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_0448 :
    rowColumnCheck integerGrams directData pair2158 448 = true :=
  row_decoded_column integerGrams directData pair2158 pair0448 448 pair_query0448.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0448 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0448 52 52 7 7 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query0448.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0448 2158 448 0 0 52 7 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2158 pair_query0448 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 7 52 209 3 12 6 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3491 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_0508 :
    rowColumnCheck integerGrams directData pair2158 508 = true :=
  row_decoded_column integerGrams directData pair2158 pair0508 508 pair_query0508.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0508 23865452385123749400000000000 0 1 ((-16854584232044305223091208440) +
    (-7010868153079444176908791560)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0508 52 52 8 8 (-16854584232044305223091208440) (-7010868153079444176908791560)
    pair_query2158.permutations pair_query0508.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0508 2158 508 0 0 52 8 67 1 1 (-16854584232044305223091208440) (-16854584232044305223091208440) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0508 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 8 52 17 1
    15 5 40 1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1 ordered_query3492 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0605 (by decide +kernel) )) scalar065_05)

theorem coefficient_2158_0567 :
    rowColumnCheck integerGrams directData pair2158 567 = true :=
  row_decoded_column integerGrams directData pair2158 pair0567 567 pair_query0567.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0567 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0567 52 52 9 9 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query0567.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0567 2158 567 0 0 52 9 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0567 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 9 52 25 2
    12 3 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3493 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0339 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_0625 :
    rowColumnCheck integerGrams directData pair2158 625 = true :=
  row_decoded_column integerGrams directData pair2158 pair0625 625 pair_query0625.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0625 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0625 52 52 10 10 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query0625.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0625 2158 625 0 0 52 10 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0625 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 10 52 153
    2 12 3 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3494 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0339 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_0682 :
    rowColumnCheck integerGrams directData pair2158 682 = true :=
  row_decoded_column integerGrams directData pair2158 pair0682 682 pair_query0682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0682 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0682 52 52 11 11 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query0682.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0682 2158 682 0 0 52 11 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0682 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 11 52 145
    2 12 3 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3495 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0339 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_0738 :
    rowColumnCheck integerGrams directData pair2158 738 = true :=
  row_decoded_column integerGrams directData pair2158 pair0738 738 pair_query0738.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0738 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0738 52 52 12 12 4303256926187669454648550998 19562195458936079945351449002
    pair_query2158.permutations pair_query0738.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0738 2158 738 0 0 52 12 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0738 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 12 52 21
    2 18 9 28 1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query3496 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0513
    (by decide +kernel) )) scalar065_03)

theorem coefficient_2158_0793 :
    rowColumnCheck integerGrams directData pair2158 793 = true :=
  row_decoded_column integerGrams directData pair2158 pair0793 793 pair_query0793.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0793 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0793 52 52 13 13 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query0793.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0793 2158 793 0 0 52 13 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2158 pair_query0793 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 13 52 29 3 12 6 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3497 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_0847 :
    rowColumnCheck integerGrams directData pair2158 847 = true :=
  row_decoded_column integerGrams directData pair2158 pair0847 847 pair_query0847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0847 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0847 52 52 14 14 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query0847.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0847 2158 847 0 0 52 14 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2158 pair_query0847 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 14 52 157 3 12 6 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3498 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_0900 :
    rowColumnCheck integerGrams directData pair2158 900 = true :=
  row_decoded_column integerGrams directData pair2158 pair0900 900 pair_query0900.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0900 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0900 52 52 15 15 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query0900.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0900 2158 900 0 0 52 15 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2158 pair_query0900 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3499 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 15 52 149 3 12 6 18 1 1
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3499 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_0952 :
    rowColumnCheck integerGrams directData pair2158 952 = true :=
  row_decoded_column integerGrams directData pair2158 pair0952 952 pair_query0952.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0952 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair0952 52 52 16 16 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2158.permutations pair_query0952.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair0952 2158 952 0 0 52 16 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query0952 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16 16 52 87
    3 8 1 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3500 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0145
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2158_1003 :
    rowColumnCheck integerGrams directData pair2158 1003 = true :=
  row_decoded_column integerGrams directData pair2158 pair1003 1003 pair_query1003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1003 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1003 52 52 17 17 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1003.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1003 2158 1003 0 0 52 17 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1003 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 17 17 52 95
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3501 ordered_query1191 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1053 :
    rowColumnCheck integerGrams directData pair2158 1053 = true :=
  row_decoded_column integerGrams directData pair2158 pair1053 1053 pair_query1053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1053 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1053 52 52 18 18 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1053.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1053 2158 1053 0 0 52 18 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1053 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 18 18 52 223
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3502 ordered_query1258 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1102 :
    rowColumnCheck integerGrams directData pair2158 1102 = true :=
  row_decoded_column integerGrams directData pair2158 pair1102 1102 pair_query1102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1102 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1102 52 52 19 19 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1102.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1102 2158 1102 0 0 52 19 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1102 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3503 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 19 19 52 215
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3503 ordered_query1325 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1150 :
    rowColumnCheck integerGrams directData pair2158 1150 = true :=
  row_decoded_column integerGrams directData pair2158 pair1150 1150 pair_query1150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1150 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1150 52 52 20 20 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1150.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1150 2158 1150 0 0 52 20 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1150 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3504 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 20 52 83
    3 9 4 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3504 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0166 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1197 :
    rowColumnCheck integerGrams directData pair2158 1197 = true :=
  row_decoded_column integerGrams directData pair2158 pair1197 1197 pair_query1197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1197 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1197 52 52 21 21 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query1197.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1197 2158 1197 0 0 52 21 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1197 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3505 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 21 21 52 19
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3505 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_1243 :
    rowColumnCheck integerGrams directData pair2158 1243 = true :=
  row_decoded_column integerGrams directData pair2158 pair1243 1243 pair_query1243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1243 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1243 52 52 22 22 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1243.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1243 2158 1243 0 0 52 22 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1243 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3506 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 22 52 23
    3 9 4 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3506 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0166
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1288 :
    rowColumnCheck integerGrams directData pair2158 1288 = true :=
  row_decoded_column integerGrams directData pair2158 pair1288 1288 pair_query1288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1288 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1288 52 52 23 23 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2158.permutations pair_query1288.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1288 2158 1288 0 0 52 23 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1288 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3507 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 23 23 52 119
    3 8 1 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3507 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0145
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2158_1332 :
    rowColumnCheck integerGrams directData pair2158 1332 = true :=
  row_decoded_column integerGrams directData pair2158 pair1332 1332 pair_query1332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1332 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1332 52 52 24 24 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1332.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1332 2158 1332 0 0 52 24 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1332 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3508 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 24 24 52 127
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3508 ordered_query1660 mixed_map127 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1375 :
    rowColumnCheck integerGrams directData pair2158 1375 = true :=
  row_decoded_column integerGrams directData pair2158 pair1375 1375 pair_query1375.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1375 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1375 52 52 25 25 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1375.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1375 2158 1375 0 0 52 25 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1375 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3509 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 25 25 52 255
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3509 ordered_query1727 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1417 :
    rowColumnCheck integerGrams directData pair2158 1417 = true :=
  row_decoded_column integerGrams directData pair2158 pair1417 1417 pair_query1417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1417 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1417 52 52 26 26 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1417.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1417 2158 1417 0 0 52 26 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1417 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3510 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 26 26 52 247
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3510 ordered_query1794 mixed_map247 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1458 :
    rowColumnCheck integerGrams directData pair2158 1458 = true :=
  row_decoded_column integerGrams directData pair2158 pair1458 1458 pair_query1458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1458 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1458 52 52 27 27 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1458.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1458 2158 1458 0 0 52 27 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1458 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3511 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 27 27 52 115
    3 9 4 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3511 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0166 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1498 :
    rowColumnCheck integerGrams directData pair2158 1498 = true :=
  row_decoded_column integerGrams directData pair2158 pair1498 1498 pair_query1498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1498 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1498 52 52 28 28 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query1498.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1498 2158 1498 0 0 52 28 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1498 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 28 28 52 51
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3512 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_1537 :
    rowColumnCheck integerGrams directData pair2158 1537 = true :=
  row_decoded_column integerGrams directData pair2158 pair1537 1537 pair_query1537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1537 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1537 52 52 29 29 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1537.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1537 2158 1537 0 0 52 29 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1537 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3513 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 29 52 55
    3 9 4 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3513 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0166
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1575 :
    rowColumnCheck integerGrams directData pair2158 1575 = true :=
  row_decoded_column integerGrams directData pair2158 pair1575 1575 pair_query1575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1575 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1575 52 52 30 30 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2158.permutations pair_query1575.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1575 2158 1575 0 0 52 30 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1575 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3514 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 30 30 52 117
    3 8 1 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3514 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0145 (by decide +kernel) )) scalar065_01)

theorem coefficient_2158_1612 :
    rowColumnCheck integerGrams directData pair2158 1612 = true :=
  row_decoded_column integerGrams directData pair2158 pair1612 1612 pair_query1612.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1612 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1612 52 52 31 31 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1612.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1612 2158 1612 0 0 52 31 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1612 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 31 31 52 125
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3515 ordered_query2129 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1648 :
    rowColumnCheck integerGrams directData pair2158 1648 = true :=
  row_decoded_column integerGrams directData pair2158 pair1648 1648 pair_query1648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1648 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1648 52 52 32 32 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1648.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1648 2158 1648 0 0 52 32 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1648 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 32 32 52 253
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3516 ordered_query2196 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1683 :
    rowColumnCheck integerGrams directData pair2158 1683 = true :=
  row_decoded_column integerGrams directData pair2158 pair1683 1683 pair_query1683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1683 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1683 52 52 33 33 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2158.permutations pair_query1683.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1683 2158 1683 0 0 52 33 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1683 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 33 33 52 245
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3517 ordered_query2263 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2158_1717 :
    rowColumnCheck integerGrams directData pair2158 1717 = true :=
  row_decoded_column integerGrams directData pair2158 pair1717 1717 pair_query1717.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1717 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1717 52 52 34 34 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1717.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1717 2158 1717 0 0 52 34 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1717 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 34 34 52 113
    3 9 4 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3518 ordered_query2330 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0166 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1750 :
    rowColumnCheck integerGrams directData pair2158 1750 = true :=
  row_decoded_column integerGrams directData pair2158 pair1750 1750 pair_query1750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1750 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1750 52 52 35 35 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query1750.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1750 2158 1750 0 0 52 35 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1750 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 35 35 52 49
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3519 ordered_query2397 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_1782 :
    rowColumnCheck integerGrams directData pair2158 1782 = true :=
  row_decoded_column integerGrams directData pair2158 pair1782 1782 pair_query1782.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1782 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1782 52 52 36 36 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1782.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1782 2158 1782 0 0 52 36 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1782 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3520 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 36 36 52 53
    3 9 4 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3520 ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0166 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1813 :
    rowColumnCheck integerGrams directData pair2158 1813 = true :=
  row_decoded_column integerGrams directData pair2158 pair1813 1813 pair_query1813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1813 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1813 52 52 37 37 4303256926187669454648550998 19562195458936079945351449002
    pair_query2158.permutations pair_query1813.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1813 2158 1813 0 0 52 37 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1813 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3521 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 37 52 84
    2 21 24 28 (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query3521 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0612 (by decide +kernel) )) scalar065_03)

theorem coefficient_2158_1843 :
    rowColumnCheck integerGrams directData pair2158 1843 = true :=
  row_decoded_column integerGrams directData pair2158 pair1843 1843 pair_query1843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1843 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1843 52 52 38 38 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1843.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1843 2158 1843 0 0 52 38 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1843 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3522 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 38 38 52 92
    3 15 16 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3522 ordered_query2598 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0286 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1872 :
    rowColumnCheck integerGrams directData pair2158 1872 = true :=
  row_decoded_column integerGrams directData pair2158 pair1872 1872 pair_query1872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1872 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1872 52 52 39 39 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1872.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1872 2158 1872 0 0 52 39 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1872 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3523 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 39 52 220
    3 15 16 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3523 ordered_query2665 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0286 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1900 :
    rowColumnCheck integerGrams directData pair2158 1900 = true :=
  row_decoded_column integerGrams directData pair2158 pair1900 1900 pair_query1900.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1900 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1900 52 52 40 40 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query1900.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1900 2158 1900 0 0 52 40 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1900 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 40 40 52 212
    3 15 16 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3524 ordered_query2732 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0286 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_1927 :
    rowColumnCheck integerGrams directData pair2158 1927 = true :=
  row_decoded_column integerGrams directData pair2158 pair1927 1927 pair_query1927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1927 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1927 52 52 41 41 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query2158.permutations pair_query1927.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1927 2158 1927 0 0 52 41 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1927 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 41 52 80
    2 22 27 28 1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query3525 ordered_query2799 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0643 (by decide +kernel) )) scalar065_07)

theorem coefficient_2158_1953 :
    rowColumnCheck integerGrams directData pair2158 1953 = true :=
  row_decoded_column integerGrams directData pair2158 pair1953 1953 pair_query1953.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1953 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1953 52 52 42 42 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query2158.permutations pair_query1953.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1953 2158 1953 0 0 52 42 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1953 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 42 52 16
    1 25 35 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query3526 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1035 (by decide +kernel) )) scalar065_08)

theorem coefficient_2158_1978 :
    rowColumnCheck integerGrams directData pair2158 1978 = true :=
  row_decoded_column integerGrams directData pair2158 pair1978 1978 pair_query1978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair1978 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair1978 52 52 43 43 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query2158.permutations pair_query1978.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair1978 2158 1978 0 0 52 43 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query1978 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 43 52 20
    2 22 27 28 (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query3527 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0643 (by decide +kernel) )) scalar065_07)

theorem coefficient_2158_2002 :
    rowColumnCheck integerGrams directData pair2158 2002 = true :=
  row_decoded_column integerGrams directData pair2158 pair2002 2002 pair_query2002.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2002 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2002 52 52 44 44 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2002.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2002 2158 2002 0 0 52 44 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2002 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 44 44 52 86
    3 14 17 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3528 ordered_query3000 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0269 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_2025 :
    rowColumnCheck integerGrams directData pair2158 2025 = true :=
  row_decoded_column integerGrams directData pair2158 pair2025 2025 pair_query2025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2025 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2025 52 52 45 45 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2025.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2025 2158 2025 0 0 52 45 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2025 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 45 45 52 118
    3 14 17 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3529 ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0269 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_2047 :
    rowColumnCheck integerGrams directData pair2158 2047 = true :=
  row_decoded_column integerGrams directData pair2158 pair2047 2047 pair_query2047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2047 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2047 52 52 46 46 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2047.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2047 2158 2047 0 0 52 46 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2047 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 46 46 52 116
    3 14 17 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3530 ordered_query3134 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0269 (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_2068 :
    rowColumnCheck integerGrams directData pair2158 2068 = true :=
  row_decoded_column integerGrams directData pair2158 pair2068 2068 pair_query2068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2068 23865452385123749400000000000 0 1 ((-16854584232044305223091208440) +
    (-7010868153079444176908791560)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2068 52 52 47 47 (-16854584232044305223091208440) (-7010868153079444176908791560)
    pair_query2158.permutations pair_query2068.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2068 2158 2068 0 0 52 47 67 1 1 (-16854584232044305223091208440) (-16854584232044305223091208440) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2068 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3531 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 47 52 68
    1 18 8 40 1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1 ordered_query3531 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0728 (by decide +kernel) )) scalar065_05)

theorem coefficient_2158_2088 :
    rowColumnCheck integerGrams directData pair2158 2088 = true :=
  row_decoded_column integerGrams directData pair2158 pair2088 2088 pair_query2088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2088 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2088 52 52 48 48 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query2088.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2088 2158 2088 0 0 52 48 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2088 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3532 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 48 52 76
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3532 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_2107 :
    rowColumnCheck integerGrams directData pair2158 2107 = true :=
  row_decoded_column integerGrams directData pair2158 pair2107 2107 pair_query2107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2107 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2107 52 52 49 49 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query2107.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2107 2158 2107 0 0 52 49 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2107 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 49 52 204
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3533 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_2125 :
    rowColumnCheck integerGrams directData pair2158 2125 = true :=
  row_decoded_column integerGrams directData pair2158 pair2125 2125 pair_query2125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2125 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2125 52 52 50 50 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query2125.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2125 2158 2125 0 0 52 50 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2125 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 50 52 196
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3534 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_2142 :
    rowColumnCheck integerGrams directData pair2158 2142 = true :=
  row_decoded_column integerGrams directData pair2158 pair2142 2142 pair_query2142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2142 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2142 52 52 51 51 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query2158.permutations pair_query2142.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2142 2158 2142 0 0 52 51 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2142 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 51 52 64
    1 28 38 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query3535 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1158 (by decide +kernel) )) scalar065_08)

theorem coefficient_2158_2158 :
    rowColumnCheck integerGrams directData pair2158 2158 = true :=
  row_decoded_column integerGrams directData pair2158 pair2158 2158 pair_query2158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2158 23865452385123749400000000000 8 1 (128695636848020381690104523970 +
    38362529847845864109895476030) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2158 52 52 52 52 128695636848020381690104523970 38362529847845864109895476030
    pair_query2158.permutations pair_query2158.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2158 2158 2158 0 0 52 52 67 1 1 128695636848020381690104523970 128695636848020381690104523970 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2158 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 52 52 0 0
    52 52 67 1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0 ordered_query3536 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3536 (by decide +kernel) )) scalar065_09)

theorem coefficient_2158_2173 :
    rowColumnCheck integerGrams directData pair2158 2173 = true :=
  row_decoded_column integerGrams directData pair2158 pair2173 2173 pair_query2173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2173 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2173 52 52 53 53 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query2158.permutations pair_query2173.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2173 2158 2173 0 0 52 53 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2173 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 53 52 4 1
    28 38 40 1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query3537 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1158 (by decide +kernel) )) scalar065_08)

theorem coefficient_2158_2187 :
    rowColumnCheck integerGrams directData pair2158 2187 = true :=
  row_decoded_column integerGrams directData pair2158 pair2187 2187 pair_query2187.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2187 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2187 52 52 54 54 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query2187.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2187 2158 2187 0 0 52 54 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2187 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 54 52 70
    2 6 15 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3538 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0183 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_2200 :
    rowColumnCheck integerGrams directData pair2158 2200 = true :=
  row_decoded_column integerGrams directData pair2158 pair2200 2200 pair_query2200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2200 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2200 52 52 55 55 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query2200.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2200 2158 2200 0 0 52 55 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2200 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3539 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 55 52 102
    2 6 15 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3539 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0183 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_2212 :
    rowColumnCheck integerGrams directData pair2158 2212 = true :=
  row_decoded_column integerGrams directData pair2158 pair2212 2212 pair_query2212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2212 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2212 52 52 56 56 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2158.permutations pair_query2212.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2212 2158 2212 0 0 52 56 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2212 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3540 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 56 56 52 100
    2 6 15 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3540 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0183 (by decide +kernel) )) scalar065_06)

theorem coefficient_2158_2223 :
    rowColumnCheck integerGrams directData pair2158 2223 = true :=
  row_decoded_column integerGrams directData pair2158 pair2223 2223 pair_query2223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2223 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2223 52 52 57 57 4303256926187669454648550998 19562195458936079945351449002
    pair_query2158.permutations pair_query2223.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2223 2158 2223 0 0 52 57 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2223 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3541 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 57 52 69
    2 21 24 28 1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query3541 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0612
    (by decide +kernel) )) scalar065_03)

theorem coefficient_2158_2233 :
    rowColumnCheck integerGrams directData pair2158 2233 = true :=
  row_decoded_column integerGrams directData pair2158 pair2233 2233 pair_query2233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2233 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2233 52 52 58 58 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2233.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2233 2158 2233 0 0 52 58 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2233 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3542 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 58 58 52 77
    3 15 16 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3542 ordered_query3938 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0286
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_2242 :
    rowColumnCheck integerGrams directData pair2158 2242 = true :=
  row_decoded_column integerGrams directData pair2158 pair2242 2242 pair_query2242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2242 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2242 52 52 59 59 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2242.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2242 2158 2242 0 0 52 59 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2242 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 59 59 52 205
    3 15 16 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3543 ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0286
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_2250 :
    rowColumnCheck integerGrams directData pair2158 2250 = true :=
  row_decoded_column integerGrams directData pair2158 pair2250 2250 pair_query2250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2250 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2250 52 52 60 60 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2250.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2250 2158 2250 0 0 52 60 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2250 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 60 60 52 197
    3 15 16 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3544 ordered_query4072 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0286
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_2257 :
    rowColumnCheck integerGrams directData pair2158 2257 = true :=
  row_decoded_column integerGrams directData pair2158 pair2257 2257 pair_query2257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2257 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2257 52 52 61 61 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query2158.permutations pair_query2257.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2257 2158 2257 0 0 52 61 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2257 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61 61 52 65
    2 22 27 28 (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query3545 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0643 (by decide +kernel) )) scalar065_07)

theorem coefficient_2158_2263 :
    rowColumnCheck integerGrams directData pair2158 2263 = true :=
  row_decoded_column integerGrams directData pair2158 pair2263 2263 pair_query2263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2263 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2263 52 52 62 62 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query2158.permutations pair_query2263.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2263 2158 2263 0 0 52 62 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2263 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 62 52 1 1
    25 35 40 1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query3546 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1035 (by decide +kernel) )) scalar065_08)

theorem coefficient_2158_2268 :
    rowColumnCheck integerGrams directData pair2158 2268 = true :=
  row_decoded_column integerGrams directData pair2158 pair2268 2268 pair_query2268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2268 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2268 52 52 63 63 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query2158.permutations pair_query2268.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2268 2158 2268 0 0 52 63 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2268 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3547 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 63 63 52 5 2
    22 27 28 1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query3547 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0643 (by decide +kernel) )) scalar065_07)

theorem coefficient_2158_2272 :
    rowColumnCheck integerGrams directData pair2158 2272 = true :=
  row_decoded_column integerGrams directData pair2158 pair2272 2272 pair_query2272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2272 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2272 52 52 64 64 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2272.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2272 2158 2272 0 0 52 64 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2272 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 64 64 52 71
    3 14 17 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3548 ordered_query4340 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0269
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_2275 :
    rowColumnCheck integerGrams directData pair2158 2275 = true :=
  row_decoded_column integerGrams directData pair2158 pair2275 2275 pair_query2275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2275 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2275 52 52 65 65 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2275.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2275 2158 2275 0 0 52 65 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2275 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3549 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 65 65 52 103
    3 14 17 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3549 ordered_query4407 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0269
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2158_2277 :
    rowColumnCheck integerGrams directData pair2158 2277 = true :=
  row_decoded_column integerGrams directData pair2158 pair2277 2277 pair_query2277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair2277 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2158 pair2277 52 52 66 66 234991000459037721666828060 23630461384664711678333171940
    pair_query2158.permutations pair_query2277.permutations (row_hnum_of_cached_queries integerGrams directData pair2158 pair2277 2158 2277 0 0 52 66 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2158 pair_query2277 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3550 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 66 66 52 101
    3 14 17 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3550 ordered_query4474 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0269 (by decide +kernel) )) scalar065_04)

theorem coefficient_2159_0004 :
    rowColumnCheck integerGrams directData pair2159 4 = true :=
  row_decoded_column integerGrams directData pair2159 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair0004 52 53 0 4 0 0 0 0 0 pair_query2159.permutations pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair0004 2159 4 4 1 18 0 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 4
    53 85 2 17 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3484 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0484 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 4 0 53 81 2 18 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0504
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 4 52 81 2 17 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3551 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 0 52 85 2 19 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query0052 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0532 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_0071 :
    rowColumnCheck integerGrams directData pair2159 71 = true :=
  row_decoded_column integerGrams directData pair2159 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0071 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair0071 52 53 1 5 0 0 0 0 0 pair_query2159.permutations pair_query0071.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair0071 2159 71 4 1 18 1 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0071 holo_map004 holo_dim1 holo_nums1 entry_holo1_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 5
    53 93 3 11 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 5 1 53 89 3 12 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3489 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0216
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 5 52 89 3 11 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3552 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 1 52 93 3 13 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3556 ordered_query0119 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_0137 :
    rowColumnCheck integerGrams directData pair2159 137 = true :=
  row_decoded_column integerGrams directData pair2159 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0137 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair0137 52 53 2 6 0 0 0 0 0 pair_query2159.permutations pair_query0137.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair0137 2159 137 4 1 18 2 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0137 holo_map004 holo_dim1 holo_nums1 entry_holo1_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 6
    53 221 3 11 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3486 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 6 2 53 217 3 12 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3490 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 6 52 217 3 11 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 2 52 221 3 13 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3557 ordered_query0186 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_0202 :
    rowColumnCheck integerGrams directData pair2159 202 = true :=
  row_decoded_column integerGrams directData pair2159 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0202 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair0202 52 53 3 7 0 0 0 0 0 pair_query2159.permutations pair_query0202.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair0202 2159 202 4 1 18 3 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0202 holo_map004 holo_dim1 holo_nums1 entry_holo1_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 7
    53 213 3 11 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 7 3 53 209 3 12 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3491 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 7 52 209 3 11 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3554 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 3 52 213 3 13 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3558 ordered_query0253 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_0512 :
    rowColumnCheck integerGrams directData pair2159 512 = true :=
  row_decoded_column integerGrams directData pair2159 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0512 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair0512 52 53 8 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2159.permutations
    pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair0512 2159 512 4 1 18 10 20 1 1 (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 12 53 17 1 15 6 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180)
    IntegerQuarticData.mixed1 ordered_query3492 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0606 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 12 8 53 21 2 18 8 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3496 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 12 52 21 2 19 9 28 1 1 (-38143431603123409315569091275) (-38143431603123409315569091275)
    IntegerQuarticData.mixed2 ordered_query3559 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0541 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    12 8 52 17 1 16 5 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3563 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0645 (by decide +kernel) )) scalar065_11)

theorem coefficient_2159_0571 :
    rowColumnCheck integerGrams directData pair2159 571 = true :=
  row_decoded_column integerGrams directData pair2159 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0571 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair0571 52 53 9 13 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2159.permutations
    pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair0571 2159 571 4 1 18 11 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 13 53 25 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3493 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    13 9 53 29 3 12 5 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3497 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 13 52 29 3 13 6 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3560
    ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 9 52 25 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3564 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2159_0629 :
    rowColumnCheck integerGrams directData pair2159 629 = true :=
  row_decoded_column integerGrams directData pair2159 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0629 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair0629 52 53 10 14 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2159.permutations
    pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair0629 2159 629 4 1 18 12 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 14 53 153 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3494 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    14 10 53 157 3 12 5 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3498 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 14 52 157 3 13 6 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3561
    ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 10 52 153 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3565 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2159_0686 :
    rowColumnCheck integerGrams directData pair2159 686 = true :=
  row_decoded_column integerGrams directData pair2159 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0686 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair0686 52 53 11 15 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2159.permutations
    pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair0686 2159 686 4 1 18 13 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 15 53 145 2 12 4 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3495 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0340 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    15 11 53 149 3 12 5 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3499 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 15 52 149 3 13 6 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3562
    ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 11 52 145 2 13 3 28 1 1
    (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3566 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0367
    (by decide +kernel) )) scalar065_12)

theorem coefficient_2159_0956 :
    rowColumnCheck integerGrams directData pair2159 956 = true :=
  row_decoded_column integerGrams directData pair2159 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair0956 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair0956 52 53 16 20 0 0 0 0 0 pair_query2159.permutations pair_query0956.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair0956 2159 956 4 1 18 4 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query0956 holo_map004 holo_dim1 holo_nums1 entry_holo1_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16
    20 53 87 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query1393 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 20 16 53 83 3 9 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3504 ordered_query1125 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 16 20 52 83 3 8 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3567 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 16 52 87 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3571 ordered_query1124 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_1198 :
    rowColumnCheck integerGrams directData pair2159 1198 = true :=
  row_decoded_column integerGrams directData pair2159 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1198 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair1198 52 53 21 22 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2159.permutations
    pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair1198 2159 1198 4 1 18 14 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 21 22 53 19 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3505 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 22 21 53 23 3 9 3 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3506 ordered_query1460 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 21 22 52 23 3 10 4 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query3572 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    22 21 52 19 2 16 6 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3573 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0454 (by decide +kernel) )) scalar065_12)

theorem coefficient_2159_1292 :
    rowColumnCheck integerGrams directData pair2159 1292 = true :=
  row_decoded_column integerGrams directData pair2159 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1292 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair1292 52 53 23 27 0 0 0 0 0 pair_query2159.permutations pair_query1292.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair1292 2159 1292 4 1 18 5 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1292 holo_map004 holo_dim1 holo_nums1 entry_holo1_0365 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 23
    27 53 119 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3507 ordered_query1862 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 27 23 53 115 3 9 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3511 ordered_query1594 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 23 27 52 115 3 8 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3574 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 27 23 52 119 3 10 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3578 ordered_query1593
    mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_1499 :
    rowColumnCheck integerGrams directData pair2159 1499 = true :=
  row_decoded_column integerGrams directData pair2159 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1499 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair1499 52 53 28 29 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2159.permutations
    pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair1499 2159 1499 4 1 18 15 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 28 29 53 51 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3512 ordered_query1996 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 29 28 53 55 3 9 3 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3513 ordered_query1929 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 28 29 52 55 3 10 4 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639)
    IntegerQuarticData.mixed3 ordered_query3579 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    29 28 52 51 2 16 6 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3580 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0454 (by decide +kernel) )) scalar065_12)

theorem coefficient_2159_1579 :
    rowColumnCheck integerGrams directData pair2159 1579 = true :=
  row_decoded_column integerGrams directData pair2159 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1579 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair1579 52 53 30 34 0 0 0 0 0 pair_query2159.permutations pair_query1579.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair1579 2159 1579 4 1 18 6 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1579 holo_map004 holo_dim1 holo_nums1 entry_holo1_0366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 30
    34 53 117 3 8 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3514 ordered_query2331 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0147 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 34 30 53 113 3 9 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3518 ordered_query2063 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 30 34 52 113 3 8 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3581 ordered_query2330
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 34 30 52 117 3 10 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3585 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0181 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_1751 :
    rowColumnCheck integerGrams directData pair2159 1751 = true :=
  row_decoded_column integerGrams directData pair2159 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1751 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair1751 52 53 35 36 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2159.permutations
    pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair1751 2159 1751 4 1 18 16 20 1 1 (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 35 36 53 49 2 15 7 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498)
    IntegerQuarticData.mixed2 ordered_query3519 ordered_query2465 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0427 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 36 35 53 53 3 9 3 18 1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3520 ordered_query2398 First066Data.first066_mixed_map053
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 35 36 52 53 3 10 4 18 1 1 (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3586 ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 36 35 52 49 2 16 6 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3587 ordered_query2397
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0454 (by decide +kernel) )) scalar065_12)

theorem coefficient_2159_1817 :
    rowColumnCheck integerGrams directData pair2159 1817 = true :=
  row_decoded_column integerGrams directData pair2159 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1817 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair1817 52 53 37 41 0 0 0 0 0 pair_query2159.permutations pair_query1817.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair1817 2159 1817 4 1 18 7 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query1817 holo_map004 holo_dim1 holo_nums1 entry_holo1_0367 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37
    41 53 84 2 21 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 41 37 53 80 2 22 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3525 ordered_query2532 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0640 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 41 52 80 2 21 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query2799
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0615 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 37 52 84 2 23 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3592 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_1954 :
    rowColumnCheck integerGrams directData pair2159 1954 = true :=
  row_decoded_column integerGrams directData pair2159 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair1954 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair1954 52 53 42 43 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2159.permutations
    pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair1954 2159 1954 4 1 18 17 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 43 53 16 1 25 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3526 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1036 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 43 42 53 20 2 22 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3527 ordered_query2867 First066Data.first066_mixed_map020
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42 43 52 20 2 23 27 28 (-1) (-1) (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3593 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 42 52 16 1 26 35 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query3594 ordered_query2866
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1075 (by decide +kernel) )) scalar065_13)

theorem coefficient_2159_2072 :
    rowColumnCheck integerGrams directData pair2159 2072 = true :=
  row_decoded_column integerGrams directData pair2159 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair2072 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair2072 52 53 47 51 0 0 0 0 0 pair_query2159.permutations pair_query2072.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair2072 2159 2072 4 1 18 8 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query2072 holo_map004 holo_dim1 holo_nums1 entry_holo1_0368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47
    51 53 68 1 18 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0748 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 51 47 53 64 1 28 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 51 52 64 1 18 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 47 52 68 1 38 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3602 ordered_query3201 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1528 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_2159 :
    rowColumnCheck integerGrams directData pair2159 2159 = true :=
  row_decoded_column integerGrams directData pair2159 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair2159 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159
    pair2159 52 53 52 53 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2159.permutations pair_query2159.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2159 pair2159 2159 2159 4 1 18 18 20 1 1 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query2159 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 53 53 0 0 52 53 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3536 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3537 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53
    52 53 4 1 28 28 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3537 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 53 52 4 1 38 38 40 1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3603
    ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 52 52 0 0 53 52 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query3604 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3603 (by decide +kernel) )) scalar065_14)

theorem coefficient_2159_2227 :
    rowColumnCheck integerGrams directData pair2159 2227 = true :=
  row_decoded_column integerGrams directData pair2159 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair2227 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2159 pair2227 52 53 57 61 0 0 0 0 0 pair_query2159.permutations pair_query2227.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2159 pair2227 2159 2227 4 1 18 9 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2159 pair_query2227 holo_map004 holo_dim1 holo_nums1 entry_holo1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57
    61 53 69 2 21 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3541 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0614 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 61 57 53 65 2 22 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3545 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0640 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 57 61 52 65 2 21 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3608 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0615 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 61 57 52 69 2 23 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3612 ordered_query3871
    mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0668 (by decide +kernel) )) scalar065_10)

theorem coefficient_2159_2264 :
    rowColumnCheck integerGrams directData pair2159 2264 = true :=
  row_decoded_column integerGrams directData pair2159 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2159 pair2264 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2159 pair2264 52 53 62 63 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2159.permutations
    pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData pair2159 pair2264 2159 2264 4 1 18 19 20 1 1 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2159
    pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 62 63 53 1 1 25 36 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3546 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1036 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 63 62 53 5 2 22 26 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3547 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 63 52 5 2 23 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query3613 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    63 62 52 1 1 26 35 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query3614 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1075 (by decide +kernel) )) scalar065_13)

theorem coefficient_2160_0021 :
    rowColumnCheck integerGrams directData pair2160 21 = true :=
  row_decoded_column integerGrams directData pair2160 pair0021 21 pair_query0021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair0021 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2160 pair0021 52 54 0 21 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2160.permutations
    pair_query0021.permutations (row_hnum_of_cached_queries integerGrams directData pair2160 pair0021 2160 21 70 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2160
    pair_query0021 holo_map070 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 21 54 85 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3484 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    21 0 54 19 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3505 ordered_query0054 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 0 21 52 19 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3618 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 21 0 52 85 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3639 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_2160_0280 :
    rowColumnCheck integerGrams directData pair2160 280 = true :=
  row_decoded_column integerGrams directData pair2160 pair0280 280 pair_query0280.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair0280 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2160 pair0280 52 54 4 22 0 0 0 0 0 pair_query2160.permutations pair_query0280.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2160 pair0280 2160 280 70 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2160 pair_query0280 holo_map070 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    4 22 54 81 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 22 4 54 23 3 9 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3506 ordered_query0322 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 4 22 52 23 3 11 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3622 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 4 52 81 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3640 ordered_query0320 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_2160_0516 :
    rowColumnCheck integerGrams directData pair2160 516 = true :=
  row_decoded_column integerGrams directData pair2160 pair0516 516 pair_query0516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair0516 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2160 pair0516 52 54 8 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2160.permutations
    pair_query0516.permutations (row_hnum_of_cached_queries integerGrams directData pair2160 pair0516 2160 516 70 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2160
    pair_query0516 holo_map070 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 8 16 54 17 1 15 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3492 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 16 8 54 87 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3500 ordered_query0590 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 8 16 52 87 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3626 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    16 8 52 17 1 17 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3634 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0685 (by decide +kernel) )) scalar063_03)

theorem coefficient_2160_0575 :
    rowColumnCheck integerGrams directData pair2160 575 = true :=
  row_decoded_column integerGrams directData pair2160 pair0575 575 pair_query0575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair0575 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2160 pair0575 52 54 9 17 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2160.permutations
    pair_query0575.permutations (row_hnum_of_cached_queries integerGrams directData pair2160 pair0575 2160 575 70 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2160
    pair_query0575 holo_map070 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 17 54 25 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3493 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    17 9 54 95 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3501 ordered_query0657 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 9 17 52 95 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3627
    ordered_query1191 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 9 52 25 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3635 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2160_0633 :
    rowColumnCheck integerGrams directData pair2160 633 = true :=
  row_decoded_column integerGrams directData pair2160 pair0633 633 pair_query0633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair0633 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2160 pair0633 52 54 10 18 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2160.permutations
    pair_query0633.permutations (row_hnum_of_cached_queries integerGrams directData pair2160 pair0633 2160 633 70 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2160
    pair_query0633 holo_map070 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 18 54 153 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3494 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    18 10 54 223 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3502 ordered_query0724 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 10 18 52 223 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3628
    ordered_query1258 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 18 10 52 153 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3636 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2160_0690 :
    rowColumnCheck integerGrams directData pair2160 690 = true :=
  row_decoded_column integerGrams directData pair2160 pair0690 690 pair_query0690.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2160 pair0690 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2160 pair0690 52 54 11 19 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2160.permutations
    pair_query0690.permutations (row_hnum_of_cached_queries integerGrams directData pair2160 pair0690 2160 690 70 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2160
    pair_query0690 holo_map070 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 19 54 145 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3495 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    19 11 54 215 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3503 ordered_query0791 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 11 19 52 215 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3629
    ordered_query1325 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 11 52 145 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3637 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
