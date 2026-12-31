/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051/ColumnBatches/Batch000.coefficient_2142_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2142_0000 :
    rowColumnCheck integerGrams directData pair2142 0 = true :=
  row_decoded_column integerGrams directData pair2142 pair0000 0 pair_query0000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0000 23865452385123749400000000000 0 1 (13135302069803622023860130040 +
    (-37000754454927371423860130040)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0000 51 51 0 0 13135302069803622023860130040 (-37000754454927371423860130040)
    pair_query2142.permutations pair_query0000.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0000 2142 0 0 0 51 0 67 1 1 13135302069803622023860130040 13135302069803622023860130040 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0000 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3417 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 0 51 21 2
    17 0 28 1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2 ordered_query3417 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0476 (by decide +kernel) )) scalar065_00)

theorem coefficient_2142_0067 :
    rowColumnCheck integerGrams directData pair2142 67 = true :=
  row_decoded_column integerGrams directData pair2142 pair0067 67 pair_query0067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0067 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0067 51 51 1 1 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2142.permutations pair_query0067.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0067 2142 67 0 0 51 1 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0067 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3418 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 1 1 51 29 3
    11 0 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3418 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0198
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2142_0133 :
    rowColumnCheck integerGrams directData pair2142 133 = true :=
  row_decoded_column integerGrams directData pair2142 pair0133 133 pair_query0133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0133 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0133 51 51 2 2 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2142.permutations pair_query0133.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0133 2142 133 0 0 51 2 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0133 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3419 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 2 2 51 157 3
    11 0 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3419 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0198
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2142_0198 :
    rowColumnCheck integerGrams directData pair2142 198 = true :=
  row_decoded_column integerGrams directData pair2142 pair0198 198 pair_query0198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0198 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0198 51 51 3 3 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2142.permutations pair_query0198.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0198 2142 198 0 0 51 3 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0198 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3420 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 3 3 51 149 3
    11 0 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3420 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0198
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2142_0262 :
    rowColumnCheck integerGrams directData pair2142 262 = true :=
  row_decoded_column integerGrams directData pair2142 pair0262 262 pair_query0262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0262 23865452385123749400000000000 0 1 ((-16854584232044305223091208440) +
    (-7010868153079444176908791560)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0262 51 51 4 4 (-16854584232044305223091208440) (-7010868153079444176908791560)
    pair_query2142.permutations pair_query0262.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0262 2142 262 0 0 51 4 67 1 1 (-16854584232044305223091208440) (-16854584232044305223091208440) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0262 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3421 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 4 51 17 1
    14 4 40 1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1 ordered_query3421 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0564 (by decide +kernel) )) scalar065_05)

theorem coefficient_2142_0325 :
    rowColumnCheck integerGrams directData pair2142 325 = true :=
  row_decoded_column integerGrams directData pair2142 pair0325 325 pair_query0325.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0325 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0325 51 51 5 5 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query0325.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0325 2142 325 0 0 51 5 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0325 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3422 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 5 51 25 2
    11 2 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3422 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0310 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_0387 :
    rowColumnCheck integerGrams directData pair2142 387 = true :=
  row_decoded_column integerGrams directData pair2142 pair0387 387 pair_query0387.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0387 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0387 51 51 6 6 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query0387.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0387 2142 387 0 0 51 6 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0387 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3423 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 6 51 153 2
    11 2 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3423 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0310 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_0448 :
    rowColumnCheck integerGrams directData pair2142 448 = true :=
  row_decoded_column integerGrams directData pair2142 pair0448 448 pair_query0448.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0448 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0448 51 51 7 7 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query0448.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0448 2142 448 0 0 51 7 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0448 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3424 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 7 51 145 2
    11 2 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3424 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0310 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_0508 :
    rowColumnCheck integerGrams directData pair2142 508 = true :=
  row_decoded_column integerGrams directData pair2142 pair0508 508 pair_query0508.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0508 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0508 51 51 8 8 4303256926187669454648550998 19562195458936079945351449002
    pair_query2142.permutations pair_query0508.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0508 2142 508 0 0 51 8 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0508 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3425 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 8 51 81 2
    19 8 28 (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query3425 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0540 (by decide +kernel) )) scalar065_03)

theorem coefficient_2142_0567 :
    rowColumnCheck integerGrams directData pair2142 567 = true :=
  row_decoded_column integerGrams directData pair2142 pair0567 567 pair_query0567.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0567 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0567 51 51 9 9 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query0567.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0567 2142 567 0 0 51 9 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2142 pair_query0567 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3426 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 9 51 89 3 13 5 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3426 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0239
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_0625 :
    rowColumnCheck integerGrams directData pair2142 625 = true :=
  row_decoded_column integerGrams directData pair2142 pair0625 625 pair_query0625.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0625 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0625 51 51 10 10 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query0625.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0625 2142 625 0 0 51 10 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2142 pair_query0625 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3427 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 10 51 217 3 13 5 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3427 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0239
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_0682 :
    rowColumnCheck integerGrams directData pair2142 682 = true :=
  row_decoded_column integerGrams directData pair2142 pair0682 682 pair_query0682.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0682 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0682 51 51 11 11 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query0682.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0682 2142 682 0 0 51 11 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2142 pair_query0682 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3428 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 11 51 209 3 13 5 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3428 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0239
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_0738 :
    rowColumnCheck integerGrams directData pair2142 738 = true :=
  row_decoded_column integerGrams directData pair2142 pair0738 738 pair_query0738.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0738 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0738 51 51 12 12 4303256926187669454648550998 19562195458936079945351449002
    pair_query2142.permutations pair_query0738.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0738 2142 738 0 0 51 12 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0738 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3429 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 12 51 85
    2 18 9 28 (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query3429 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0513 (by decide +kernel) )) scalar065_03)

theorem coefficient_2142_0793 :
    rowColumnCheck integerGrams directData pair2142 793 = true :=
  row_decoded_column integerGrams directData pair2142 pair0793 793 pair_query0793.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0793 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0793 51 51 13 13 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query0793.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0793 2142 793 0 0 51 13 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2142 pair_query0793 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3430 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 13 51 93 3 12 6 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3430 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_0847 :
    rowColumnCheck integerGrams directData pair2142 847 = true :=
  row_decoded_column integerGrams directData pair2142 pair0847 847 pair_query0847.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0847 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0847 51 51 14 14 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query0847.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0847 2142 847 0 0 51 14 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2142 pair_query0847 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3431 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 14 51 221 3 12 6 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3431 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_0900 :
    rowColumnCheck integerGrams directData pair2142 900 = true :=
  row_decoded_column integerGrams directData pair2142 pair0900 900 pair_query0900.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0900 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0900 51 51 15 15 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query0900.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0900 2142 900 0 0 51 15 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _ IntegerQuarticData.holo0
    pair_query2142 pair_query0900 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 15 51 213 3 12 6 18 (-1) (-1)
    23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3432 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0222
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_0952 :
    rowColumnCheck integerGrams directData pair2142 952 = true :=
  row_decoded_column integerGrams directData pair2142 pair0952 952 pair_query0952.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair0952 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair0952 51 51 16 16 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2142.permutations pair_query0952.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair0952 2142 952 0 0 51 16 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query0952 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 16 16 51 23
    3 8 1 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3433 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0145
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2142_1003 :
    rowColumnCheck integerGrams directData pair2142 1003 = true :=
  row_decoded_column integerGrams directData pair2142 pair1003 1003 pair_query1003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1003 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1003 51 51 17 17 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1003.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1003 2142 1003 0 0 51 17 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1003 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 17 17 51 31
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3434 ordered_query1190 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1053 :
    rowColumnCheck integerGrams directData pair2142 1053 = true :=
  row_decoded_column integerGrams directData pair2142 pair1053 1053 pair_query1053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1053 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1053 51 51 18 18 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1053.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1053 2142 1053 0 0 51 18 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1053 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 18 18 51 159
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3435 ordered_query1257 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1102 :
    rowColumnCheck integerGrams directData pair2142 1102 = true :=
  row_decoded_column integerGrams directData pair2142 pair1102 1102 pair_query1102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1102 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1102 51 51 19 19 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1102.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1102 2142 1102 0 0 51 19 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1102 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 19 19 51 151
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3436 ordered_query1324 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1150 :
    rowColumnCheck integerGrams directData pair2142 1150 = true :=
  row_decoded_column integerGrams directData pair2142 pair1150 1150 pair_query1150.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1150 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1150 51 51 20 20 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query1150.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1150 2142 1150 0 0 51 20 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1150 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3437 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20 20 51 19
    2 14 5 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3437 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0397 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_1197 :
    rowColumnCheck integerGrams directData pair2142 1197 = true :=
  row_decoded_column integerGrams directData pair2142 pair1197 1197 pair_query1197.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1197 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1197 51 51 21 21 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1197.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1197 2142 1197 0 0 51 21 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1197 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3438 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 21 51 83
    3 10 3 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3438 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0183 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1243 :
    rowColumnCheck integerGrams directData pair2142 1243 = true :=
  row_decoded_column integerGrams directData pair2142 pair1243 1243 pair_query1243.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1243 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1243 51 51 22 22 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1243.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1243 2142 1243 0 0 51 22 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1243 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3439 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 22 51 87
    3 9 4 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3439 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0166 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1288 :
    rowColumnCheck integerGrams directData pair2142 1288 = true :=
  row_decoded_column integerGrams directData pair2142 pair1288 1288 pair_query1288.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1288 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1288 51 51 23 23 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2142.permutations pair_query1288.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1288 2142 1288 0 0 51 23 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1288 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3440 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 23 23 51 55
    3 8 1 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3440 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0145
    (by decide +kernel) )) scalar065_01)

theorem coefficient_2142_1332 :
    rowColumnCheck integerGrams directData pair2142 1332 = true :=
  row_decoded_column integerGrams directData pair2142 pair1332 1332 pair_query1332.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1332 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1332 51 51 24 24 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1332.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1332 2142 1332 0 0 51 24 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1332 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3441 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 24 24 51 63
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3441 ordered_query1659 mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1375 :
    rowColumnCheck integerGrams directData pair2142 1375 = true :=
  row_decoded_column integerGrams directData pair2142 pair1375 1375 pair_query1375.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1375 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1375 51 51 25 25 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1375.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1375 2142 1375 0 0 51 25 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1375 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3442 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 25 25 51 191
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3442 ordered_query1726 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1417 :
    rowColumnCheck integerGrams directData pair2142 1417 = true :=
  row_decoded_column integerGrams directData pair2142 pair1417 1417 pair_query1417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1417 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1417 51 51 26 26 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1417.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1417 2142 1417 0 0 51 26 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1417 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3443 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 26 26 51 183
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3443 ordered_query1793 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1458 :
    rowColumnCheck integerGrams directData pair2142 1458 = true :=
  row_decoded_column integerGrams directData pair2142 pair1458 1458 pair_query1458.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1458 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1458 51 51 27 27 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query1458.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1458 2142 1458 0 0 51 27 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1458 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3444 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27 27 51 51
    2 14 5 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3444 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0397 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_1498 :
    rowColumnCheck integerGrams directData pair2142 1498 = true :=
  row_decoded_column integerGrams directData pair2142 pair1498 1498 pair_query1498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1498 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1498 51 51 28 28 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1498.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1498 2142 1498 0 0 51 28 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1498 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 28 51 115
    3 10 3 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3445 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0183 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1537 :
    rowColumnCheck integerGrams directData pair2142 1537 = true :=
  row_decoded_column integerGrams directData pair2142 pair1537 1537 pair_query1537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1537 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1537 51 51 29 29 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1537.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1537 2142 1537 0 0 51 29 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1537 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 29 29 51 119
    3 9 4 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3446 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0166 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1575 :
    rowColumnCheck integerGrams directData pair2142 1575 = true :=
  row_decoded_column integerGrams directData pair2142 pair1575 1575 pair_query1575.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1575 23865452385123749400000000000 0 1 ((-22596649537073965536140717760) +
    (-1268802848049783863859282240)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1575 51 51 30 30 (-22596649537073965536140717760) (-1268802848049783863859282240)
    pair_query2142.permutations pair_query1575.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1575 2142 1575 0 0 51 30 67 1 1 (-22596649537073965536140717760) (-22596649537073965536140717760) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1575 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3447 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 30 30 51 53
    3 8 1 18 1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3 ordered_query3447 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0145 (by decide +kernel) )) scalar065_01)

theorem coefficient_2142_1612 :
    rowColumnCheck integerGrams directData pair2142 1612 = true :=
  row_decoded_column integerGrams directData pair2142 pair1612 1612 pair_query1612.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1612 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1612 51 51 31 31 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1612.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1612 2142 1612 0 0 51 31 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1612 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3448 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 31 31 51 61
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3448 ordered_query2128 mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1648 :
    rowColumnCheck integerGrams directData pair2142 1648 = true :=
  row_decoded_column integerGrams directData pair2142 pair1648 1648 pair_query1648.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1648 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1648 51 51 32 32 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1648.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1648 2142 1648 0 0 51 32 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1648 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3449 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 32 32 51 189
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3449 ordered_query2195 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1683 :
    rowColumnCheck integerGrams directData pair2142 1683 = true :=
  row_decoded_column integerGrams directData pair2142 pair1683 1683 pair_query1683.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1683 23865452385123749400000000000 0 1 ((-18787818484838928552478771320) +
    (-5077633900284820847521228680)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1683 51 51 33 33 (-18787818484838928552478771320) (-5077633900284820847521228680)
    pair_query2142.permutations pair_query1683.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1683 2142 1683 0 0 51 33 67 1 1 (-18787818484838928552478771320) (-18787818484838928552478771320) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1683 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3450 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 33 33 51 181
    4 4 1 6 1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4 ordered_query3450 ordered_query2262 mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0025
    (by decide +kernel) )) scalar065_02)

theorem coefficient_2142_1717 :
    rowColumnCheck integerGrams directData pair2142 1717 = true :=
  row_decoded_column integerGrams directData pair2142 pair1717 1717 pair_query1717.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1717 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1717 51 51 34 34 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query1717.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1717 2142 1717 0 0 51 34 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1717 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34 34 51 49
    2 14 5 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3451 ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0397 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_1750 :
    rowColumnCheck integerGrams directData pair2142 1750 = true :=
  row_decoded_column integerGrams directData pair2142 pair1750 1750 pair_query1750.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1750 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1750 51 51 35 35 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1750.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1750 2142 1750 0 0 51 35 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1750 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3452 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 35 35 51 113
    3 10 3 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3452 ordered_query2396 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0183 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1782 :
    rowColumnCheck integerGrams directData pair2142 1782 = true :=
  row_decoded_column integerGrams directData pair2142 pair1782 1782 pair_query1782.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1782 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1782 51 51 36 36 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1782.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1782 2142 1782 0 0 51 36 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1782 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3453 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 36 36 51 117
    3 9 4 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3453 ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0166 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1813 :
    rowColumnCheck integerGrams directData pair2142 1813 = true :=
  row_decoded_column integerGrams directData pair2142 pair1813 1813 pair_query1813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1813 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1813 51 51 37 37 4303256926187669454648550998 19562195458936079945351449002
    pair_query2142.permutations pair_query1813.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1813 2142 1813 0 0 51 37 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1813 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3454 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 37 51 20
    2 21 24 28 (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query3454 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0612 (by decide +kernel) )) scalar065_03)

theorem coefficient_2142_1843 :
    rowColumnCheck integerGrams directData pair2142 1843 = true :=
  row_decoded_column integerGrams directData pair2142 pair1843 1843 pair_query1843.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1843 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1843 51 51 38 38 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1843.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1843 2142 1843 0 0 51 38 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1843 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 38 38 51 28
    3 15 16 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3455 ordered_query2597 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0286 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1872 :
    rowColumnCheck integerGrams directData pair2142 1872 = true :=
  row_decoded_column integerGrams directData pair2142 pair1872 1872 pair_query1872.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1872 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1872 51 51 39 39 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1872.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1872 2142 1872 0 0 51 39 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1872 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 39 51 156
    3 15 16 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3456 ordered_query2664 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0286 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1900 :
    rowColumnCheck integerGrams directData pair2142 1900 = true :=
  row_decoded_column integerGrams directData pair2142 pair1900 1900 pair_query1900.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1900 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1900 51 51 40 40 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query1900.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1900 2142 1900 0 0 51 40 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1900 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 40 40 51 148
    3 15 16 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3457 ordered_query2731 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0286 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_1927 :
    rowColumnCheck integerGrams directData pair2142 1927 = true :=
  row_decoded_column integerGrams directData pair2142 pair1927 1927 pair_query1927.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1927 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1927 51 51 41 41 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query2142.permutations pair_query1927.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1927 2142 1927 0 0 51 41 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1927 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3458 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 41 51 16
    1 24 34 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query3458 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0994 (by decide +kernel) )) scalar065_08)

theorem coefficient_2142_1953 :
    rowColumnCheck integerGrams directData pair2142 1953 = true :=
  row_decoded_column integerGrams directData pair2142 pair1953 1953 pair_query1953.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1953 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1953 51 51 42 42 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query2142.permutations pair_query1953.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1953 2142 1953 0 0 51 42 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1953 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3459 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 42 51 80
    2 23 26 28 1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query3459 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0670 (by decide +kernel) )) scalar065_07)

theorem coefficient_2142_1978 :
    rowColumnCheck integerGrams directData pair2142 1978 = true :=
  row_decoded_column integerGrams directData pair2142 pair1978 1978 pair_query1978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair1978 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair1978 51 51 43 43 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query2142.permutations pair_query1978.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair1978 2142 1978 0 0 51 43 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query1978 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3460 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 43 51 84
    2 22 27 28 1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query3460 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0643 (by decide +kernel) )) scalar065_07)

theorem coefficient_2142_2002 :
    rowColumnCheck integerGrams directData pair2142 2002 = true :=
  row_decoded_column integerGrams directData pair2142 pair2002 2002 pair_query2002.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2002 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2002 51 51 44 44 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2002.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2002 2142 2002 0 0 51 44 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2002 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 44 44 51 22
    3 14 17 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3461 ordered_query2999 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0269 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_2025 :
    rowColumnCheck integerGrams directData pair2142 2025 = true :=
  row_decoded_column integerGrams directData pair2142 pair2025 2025 pair_query2025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2025 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2025 51 51 45 45 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2025.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2025 2142 2025 0 0 51 45 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2025 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3462 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 45 45 51 54
    3 14 17 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3462 ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0269 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_2047 :
    rowColumnCheck integerGrams directData pair2142 2047 = true :=
  row_decoded_column integerGrams directData pair2142 pair2047 2047 pair_query2047.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2047 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2047 51 51 46 46 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2047.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2047 2142 2047 0 0 51 46 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2047 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 46 46 51 52
    3 14 17 18 (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3463 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0269 (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_2068 :
    rowColumnCheck integerGrams directData pair2142 2068 = true :=
  row_decoded_column integerGrams directData pair2142 pair2068 2068 pair_query2068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2068 23865452385123749400000000000 0 1 ((-16854584232044305223091208440) +
    (-7010868153079444176908791560)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2068 51 51 47 47 (-16854584232044305223091208440) (-7010868153079444176908791560)
    pair_query2142.permutations pair_query2068.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2068 2142 2068 0 0 51 47 67 1 1 (-16854584232044305223091208440) (-16854584232044305223091208440) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2068 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 47 51 4 1
    18 8 40 1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1 ordered_query3464 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0728
    (by decide +kernel) )) scalar065_05)

theorem coefficient_2142_2088 :
    rowColumnCheck integerGrams directData pair2142 2088 = true :=
  row_decoded_column integerGrams directData pair2142 pair2088 2088 pair_query2088.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2088 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2088 51 51 48 48 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query2088.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2088 2142 2088 0 0 51 48 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2088 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3465 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 48 51 12
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3465 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_2107 :
    rowColumnCheck integerGrams directData pair2142 2107 = true :=
  row_decoded_column integerGrams directData pair2142 pair2107 2107 pair_query2107.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2107 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2107 51 51 49 49 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query2107.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2107 2142 2107 0 0 51 49 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2107 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3466 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 49 51 140
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3466 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_2125 :
    rowColumnCheck integerGrams directData pair2142 2125 = true :=
  row_decoded_column integerGrams directData pair2142 pair2125 2125 pair_query2125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2125 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2125 51 51 50 50 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query2125.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2125 2142 2125 0 0 51 50 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2125 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3467 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 50 51 132
    2 15 6 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3467 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0426 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_2142 :
    rowColumnCheck integerGrams directData pair2142 2142 = true :=
  row_decoded_column integerGrams directData pair2142 pair2142 2142 pair_query2142.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2142 23865452385123749400000000000 8 1 (128695636848020381690104523970 +
    38362529847845864109895476030) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2142 51 51 51 51 128695636848020381690104523970 38362529847845864109895476030
    pair_query2142.permutations pair_query2142.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2142 2142 2142 0 0 51 51 67 1 1 128695636848020381690104523970 128695636848020381690104523970 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2142 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3468 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 51 51 0 0
    51 51 67 1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0 ordered_query3468 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3468 (by decide +kernel) )) scalar065_09)

theorem coefficient_2142_2158 :
    rowColumnCheck integerGrams directData pair2142 2158 = true :=
  row_decoded_column integerGrams directData pair2142 pair2158 2158 pair_query2158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2158 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2158 51 51 52 52 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query2142.permutations pair_query2158.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2158 2142 2158 0 0 51 52 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2158 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3469 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 52 51 64
    1 38 28 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query3469 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1548 (by decide +kernel) )) scalar065_08)

theorem coefficient_2142_2173 :
    rowColumnCheck integerGrams directData pair2142 2173 = true :=
  row_decoded_column integerGrams directData pair2142 pair2173 2173 pair_query2173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2173 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2173 51 51 53 53 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query2142.permutations pair_query2173.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2173 2142 2173 0 0 51 53 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2173 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 53 51 68
    1 28 38 40 (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query3470 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1158 (by decide +kernel) )) scalar065_08)

theorem coefficient_2142_2187 :
    rowColumnCheck integerGrams directData pair2142 2187 = true :=
  row_decoded_column integerGrams directData pair2142 pair2187 2187 pair_query2187.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2187 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2187 51 51 54 54 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query2187.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2187 2142 2187 0 0 51 54 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2187 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 54 51 6 2
    6 15 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3471 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0183 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_2200 :
    rowColumnCheck integerGrams directData pair2142 2200 = true :=
  row_decoded_column integerGrams directData pair2142 pair2200 2200 pair_query2200.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2200 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2200 51 51 55 55 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query2200.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2200 2142 2200 0 0 51 55 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2200 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 55 51 38
    2 6 15 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3472 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0183 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_2212 :
    rowColumnCheck integerGrams directData pair2142 2212 = true :=
  row_decoded_column integerGrams directData pair2142 pair2212 2212 pair_query2212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2212 23865452385123749400000000000 0 1 ((-10867230747734739837421549860) +
    (-12998221637389009562578450140)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2212 51 51 56 56 (-10867230747734739837421549860) (-12998221637389009562578450140)
    pair_query2142.permutations pair_query2212.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2212 2142 2212 0 0 51 56 67 1 1 (-10867230747734739837421549860) (-10867230747734739837421549860) _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2212 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56 56 51 36
    2 6 15 28 1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2 ordered_query3473 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0183 (by decide +kernel) )) scalar065_06)

theorem coefficient_2142_2223 :
    rowColumnCheck integerGrams directData pair2142 2223 = true :=
  row_decoded_column integerGrams directData pair2142 pair2223 2223 pair_query2223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2223 23865452385123749400000000000 0 (-1) (4303256926187669454648550998 +
    19562195458936079945351449002) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2223 51 51 57 57 4303256926187669454648550998 19562195458936079945351449002
    pair_query2142.permutations pair_query2223.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2223 2142 2223 0 0 51 57 67 1 1 4303256926187669454648550998 4303256926187669454648550998 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2223 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 57 57 51 5 2
    21 24 28 1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2 ordered_query3474 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0612
    (by decide +kernel) )) scalar065_03)

theorem coefficient_2142_2233 :
    rowColumnCheck integerGrams directData pair2142 2233 = true :=
  row_decoded_column integerGrams directData pair2142 pair2233 2233 pair_query2233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2233 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2233 51 51 58 58 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2233.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2233 2142 2233 0 0 51 58 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2233 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3475 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 58 58 51 13
    3 15 16 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3475 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0286
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_2242 :
    rowColumnCheck integerGrams directData pair2142 2242 = true :=
  row_decoded_column integerGrams directData pair2142 pair2242 2242 pair_query2242.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2242 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2242 51 51 59 59 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2242.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2242 2142 2242 0 0 51 59 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2242 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3476 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 59 59 51 141
    3 15 16 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3476 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0286
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_2250 :
    rowColumnCheck integerGrams directData pair2142 2250 = true :=
  row_decoded_column integerGrams directData pair2142 pair2250 2250 pair_query2250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2250 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2250 51 51 60 60 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2250.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2250 2142 2250 0 0 51 60 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2250 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 60 60 51 133
    3 15 16 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3477 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0286
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_2257 :
    rowColumnCheck integerGrams directData pair2142 2257 = true :=
  row_decoded_column integerGrams directData pair2142 pair2257 2257 pair_query2257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2257 23865452385123749400000000000 0 (-1) (82559150183102409725700246840 +
    (-58693697797978660325700246840)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2257 51 51 61 61 82559150183102409725700246840 (-58693697797978660325700246840)
    pair_query2142.permutations pair_query2257.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2257 2142 2257 0 0 51 61 67 1 1 82559150183102409725700246840 82559150183102409725700246840 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2257 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 61 51 1 1
    24 34 40 1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1 ordered_query3478 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0994 (by decide +kernel) )) scalar065_08)

theorem coefficient_2142_2263 :
    rowColumnCheck integerGrams directData pair2142 2263 = true :=
  row_decoded_column integerGrams directData pair2142 pair2263 2263 pair_query2263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2263 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2263 51 51 62 62 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query2142.permutations pair_query2263.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2263 2142 2263 0 0 51 62 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2263 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 62 62 51 65
    2 23 26 28 (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query3479 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0670 (by decide +kernel) )) scalar065_07)

theorem coefficient_2142_2268 :
    rowColumnCheck integerGrams directData pair2142 2268 = true :=
  row_decoded_column integerGrams directData pair2142 pair2268 2268 pair_query2268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2268 23865452385123749400000000000 0 1 (39197107181384291342738126592 +
    (-63062559566508040742738126592)) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2268 51 51 63 63 39197107181384291342738126592 (-63062559566508040742738126592)
    pair_query2142.permutations pair_query2268.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2268 2142 2268 0 0 51 63 67 1 1 39197107181384291342738126592 39197107181384291342738126592 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2268 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63 63 51 69
    2 22 27 28 (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2 ordered_query3480 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0643 (by decide +kernel) )) scalar065_07)

theorem coefficient_2142_2272 :
    rowColumnCheck integerGrams directData pair2142 2272 = true :=
  row_decoded_column integerGrams directData pair2142 pair2272 2272 pair_query2272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2272 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2272 51 51 64 64 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2272.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2272 2142 2272 0 0 51 64 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2272 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 64 64 51 7 3
    14 17 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3481 ordered_query4339 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0269
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_2275 :
    rowColumnCheck integerGrams directData pair2142 2275 = true :=
  row_decoded_column integerGrams directData pair2142 pair2275 2275 pair_query2275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2275 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2275 51 51 65 65 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2275.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2275 2142 2275 0 0 51 65 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2275 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 65 65 51 39
    3 14 17 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3482 ordered_query4406 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0269
    (by decide +kernel) )) scalar065_04)

theorem coefficient_2142_2277 :
    rowColumnCheck integerGrams directData pair2142 2277 = true :=
  row_decoded_column integerGrams directData pair2142 pair2277 2277 pair_query2277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2142 pair2277 23865452385123749400000000000 0 (-1) (234991000459037721666828060 +
    23630461384664711678333171940) rfl (by decide +kernel) (by decide +kernel) (row_gram_singleton_values integerGrams directData pair2142 pair2277 51 51 66 66 234991000459037721666828060 23630461384664711678333171940
    pair_query2142.permutations pair_query2277.permutations (row_hnum_of_cached_queries integerGrams directData pair2142 pair2277 2142 2277 0 0 51 66 67 1 1 234991000459037721666828060 234991000459037721666828060 _ _
    IntegerQuarticData.holo0 pair_query2142 pair_query2277 holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums entry_holo0_3483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 66 66 51 37
    3 14 17 18 1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3 ordered_query3483 ordered_query4473 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0269 (by decide +kernel) )) scalar065_04)

theorem coefficient_2143_0012 :
    rowColumnCheck integerGrams directData pair2143 12 = true :=
  row_decoded_column integerGrams directData pair2143 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0012 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair0012 51 52 0 12 0 0 0 0 0 pair_query2143.permutations pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair0012 2143 12 64 1 18 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    0 12 52 21 2 17 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3417 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0485 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 12 0 52 85 2 18 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0504 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 12 51 85 2 17 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3484 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0485 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 0 51 21 2 18 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query0051 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0504 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_0079 :
    rowColumnCheck integerGrams directData pair2143 79 = true :=
  row_decoded_column integerGrams directData pair2143 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0079 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair0079 51 52 1 13 0 0 0 0 0 pair_query2143.permutations pair_query0079.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair0079 2143 79 64 1 18 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0079 holo_map064 holo_dim1 holo_nums1 entry_holo1_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    1 13 52 29 3 11 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3418 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 13 1 52 93 3 12 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3430 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 13 51 93 3 11 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 1 51 29 3 12 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3497 ordered_query0118 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_0145 :
    rowColumnCheck integerGrams directData pair2143 145 = true :=
  row_decoded_column integerGrams directData pair2143 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0145 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair0145 51 52 2 14 0 0 0 0 0 pair_query2143.permutations pair_query0145.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair0145 2143 145 64 1 18 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0145 holo_map064 holo_dim1 holo_nums1 entry_holo1_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    2 14 52 157 3 11 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 14 2 52 221 3 12 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3431 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 14 51 221 3 11 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3486 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 2 51 157 3 12 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3498 ordered_query0185 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_0210 :
    rowColumnCheck integerGrams directData pair2143 210 = true :=
  row_decoded_column integerGrams directData pair2143 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0210 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair0210 51 52 3 15 0 0 0 0 0 pair_query2143.permutations pair_query0210.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair0210 2143 210 64 1 18 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0210 holo_map064 holo_dim1 holo_nums1 entry_holo1_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    3 15 52 149 3 11 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3420 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 15 3 52 213 3 12 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3432 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0216 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 15 51 213 3 11 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 3 51 149 3 12 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3499 ordered_query0252 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_0266 :
    rowColumnCheck integerGrams directData pair2143 266 = true :=
  row_decoded_column integerGrams directData pair2143 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0266 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair0266 51 52 4 8 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2143.permutations
    pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair0266 2143 266 64 1 18 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query2143 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 8 52 17 1 14 5 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3421 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0565 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 8 4 52 81 2 19 9 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3425 ordered_query0320 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0541 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 8 51 81 2 18 8 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3488 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0512 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 8 4 51 17 1 15 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3492 ordered_query0319
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0604 (by decide +kernel) )) scalar065_11)

theorem coefficient_2143_0329 :
    rowColumnCheck integerGrams directData pair2143 329 = true :=
  row_decoded_column integerGrams directData pair2143 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0329 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair0329 51 52 5 9 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2143.permutations
    pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair0329 2143 329 64 1 18 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2143 pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 9 52 25 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3422 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 9 5 52 89 3 13 6 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3426 ordered_query0387 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 9 51 89 3 12 5 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3489 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 9 5 51 25 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3493 ordered_query0386 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_2143_0391 :
    rowColumnCheck integerGrams directData pair2143 391 = true :=
  row_decoded_column integerGrams directData pair2143 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0391 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair0391 51 52 6 10 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2143.permutations
    pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair0391 2143 391 64 1 18 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2143 pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 10 52 153 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3423 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 10 6 52 217 3 13 6 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3427 ordered_query0454 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 10 51 217 3 12 5 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3490 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 10 6 51 153 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3494 ordered_query0453 mixed_map153
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_2143_0452 :
    rowColumnCheck integerGrams directData pair2143 452 = true :=
  row_decoded_column integerGrams directData pair2143 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0452 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair0452 51 52 7 11 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2143.permutations
    pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair0452 2143 452 64 1 18 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2143 pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 11 52 145 2 11 3 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3424 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0311 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 11 7 52 209 3 13 6 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3428 ordered_query0521 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 11 51 209 3 12 5 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3491 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 11 7 51 145 2 12 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3495 ordered_query0520 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0338 (by decide +kernel) )) scalar065_12)

theorem coefficient_2143_0958 :
    rowColumnCheck integerGrams directData pair2143 958 = true :=
  row_decoded_column integerGrams directData pair2143 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair0958 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair0958 51 52 16 22 0 0 0 0 0 pair_query2143.permutations pair_query0958.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair0958 2143 958 64 1 18 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query0958 holo_map064 holo_dim1 holo_nums1 entry_holo1_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    16 22 52 23 3 8 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3433 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 22 16 52 87 3 9 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3439 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16 22 51 87 3 8 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 16 51 23 3 9 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3506 ordered_query1123 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0163 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_1151 :
    rowColumnCheck integerGrams directData pair2143 1151 = true :=
  row_decoded_column integerGrams directData pair2143 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1151 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair1151 51 52 20 21 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2143.permutations
    pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair1151 2143 1151 64 1 18 14 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2143 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0374 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20 21 52 19 2 14 6 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3437 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0398 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 21 20 52 83 3 10 4 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3438 ordered_query1392 mixed_map083
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 21 51 83 3 9 3 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3504 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 21 20 51 19 2 15 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3505 ordered_query1391
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0425 (by decide +kernel) )) scalar065_12)

theorem coefficient_2143_1294 :
    rowColumnCheck integerGrams directData pair2143 1294 = true :=
  row_decoded_column integerGrams directData pair2143 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1294 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair1294 51 52 23 29 0 0 0 0 0 pair_query2143.permutations pair_query1294.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair1294 2143 1294 64 1 18 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1294 holo_map064 holo_dim1 holo_nums1 entry_holo1_0365 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 23 29 52 55 3 8 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3440 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 29 23 52 119 3 9 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3446 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 23 29 51 119 3 8 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3507 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 23 51 55 3 9 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3513 ordered_query1592 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0163 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_1459 :
    rowColumnCheck integerGrams directData pair2143 1459 = true :=
  row_decoded_column integerGrams directData pair2143 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1459 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair1459 51 52 27 28 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2143.permutations
    pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair1459 2143 1459 64 1 18 15 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2143 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27 28 52 51 2 14 6 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3444 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0398 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 28 27 52 115 3 10 4 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3445 ordered_query1861 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 27 28 51 115 3 9 3 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3511 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 28 27 51 51 2 15 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3512 ordered_query1860
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0425 (by decide +kernel) )) scalar065_12)

theorem coefficient_2143_1581 :
    rowColumnCheck integerGrams directData pair2143 1581 = true :=
  row_decoded_column integerGrams directData pair2143 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1581 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair1581 51 52 30 36 0 0 0 0 0 pair_query2143.permutations pair_query1581.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair1581 2143 1581 64 1 18 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1581 holo_map064 holo_dim1 holo_nums1 entry_holo1_0366 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 30 36 52 53 3 8 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3447 ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 36 30 52 117 3 9 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3453 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 30 36 51 117 3 8 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3514 ordered_query2463
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 36 30 51 53 3 9 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3520 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0163 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_1718 :
    rowColumnCheck integerGrams directData pair2143 1718 = true :=
  row_decoded_column integerGrams directData pair2143 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1718 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair1718 51 52 34 35 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2143.permutations
    pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair1718 2143 1718 64 1 18 16 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2143 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34 35 52 49 2 14 6 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3451 ordered_query2397 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0398 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 35 34 52 113 3 10 4 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3452 ordered_query2330
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 34 35 51 113 3 9 3 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3518 ordered_query2396 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 35 34 51 49 2 15 5 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3519
    ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0425 (by decide +kernel) )) scalar065_12)

theorem coefficient_2143_1819 :
    rowColumnCheck integerGrams directData pair2143 1819 = true :=
  row_decoded_column integerGrams directData pair2143 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1819 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair1819 51 52 37 43 0 0 0 0 0 pair_query2143.permutations pair_query1819.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair1819 2143 1819 64 1 18 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query1819 holo_map064 holo_dim1 holo_nums1 entry_holo1_0367 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 37 43 52 20 2 21 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0615
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 37 52 84 2 22 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3460 ordered_query2531 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0640 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 43 51 84 2 21 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2
    ordered_query3521 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0615 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43
    37 51 20 2 22 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3527 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0640 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2143_1928 :
    rowColumnCheck integerGrams directData pair2143 1928 = true :=
  row_decoded_column integerGrams directData pair2143 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair1928 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair1928 51 52 41 42 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2143.permutations
    pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair1928 2143 1928 64 1 18 17 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2143
    pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 42 52 16 1 24 35 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3458 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0995 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 42 41 52 80 2 23 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3459 ordered_query2799 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 42 51 80 2 22 26 28 1 1 (-12620605340809135930962641940)
    (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3525 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 41 51 16 1 25 34 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query3526 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1034 (by decide +kernel) )) scalar065_13)

theorem coefficient_2143_2074 :
    rowColumnCheck integerGrams directData pair2143 2074 = true :=
  row_decoded_column integerGrams directData pair2143 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair2074 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair2074 51 52 47 53 0 0 0 0 0 pair_query2143.permutations pair_query2074.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair2074 2143 2074 64 1 18 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query2074 holo_map064 holo_dim1 holo_nums1 entry_holo1_0368 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 47 53 52 4 1 18 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3464 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0758 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 53 47 52 68 1 28 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 53 51 68 1 18 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 47 51 4 1 28 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query3200 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1128 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_2143 :
    rowColumnCheck integerGrams directData pair2143 2143 = true :=
  row_decoded_column integerGrams directData pair2143 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair2143 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143
    pair2143 51 52 51 52 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query2143.permutations pair_query2143.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2143 pair2143 2143 2143 64 1 18 18 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query2143 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 52 52 0 0 51 52 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query3468 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3469 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52
    51 52 64 1 38 38 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3469 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1558 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 52 51 64 1 28 28 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query3535
    ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 51 51 0 0 52 51 67 1 1
    21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query3536 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3535 (by decide +kernel) )) scalar065_14)

theorem coefficient_2143_2229 :
    rowColumnCheck integerGrams directData pair2143 2229 = true :=
  row_decoded_column integerGrams directData pair2143 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair2229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2143 pair2229 51 52 57 63 0 0 0 0 0 pair_query2143.permutations pair_query2229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2143 pair2229 2143 2229 64 1 18 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2143 pair_query2229 holo_map064 holo_dim1 holo_nums1 entry_holo1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    51 57 63 52 5 2 21 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3474 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0615 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 63 57 52 69 2 22 24 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3480 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0640 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 63 51 69 2 21 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3541 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0615 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 63 57 51 5 2 22 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3547 ordered_query3870 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0640 (by decide +kernel) )) scalar065_10)

theorem coefficient_2143_2258 :
    rowColumnCheck integerGrams directData pair2143 2258 = true :=
  row_decoded_column integerGrams directData pair2143 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2143 pair2258 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2143 pair2258 51 52 61 62 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query2143.permutations
    pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData pair2143 pair2258 2143 2258 64 1 18 19 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query2143
    pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 62 52 1 1 24 35 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query3478 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0995 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 62 61 52 65 2 23 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query3479 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0671 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61 62 51 65 2 22 26 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query3545 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0642 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    62 61 51 1 1 25 34 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query3546 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1034 (by decide +kernel) )) scalar065_13)

theorem coefficient_2144_0008 :
    rowColumnCheck integerGrams directData pair2144 8 = true :=
  row_decoded_column integerGrams directData pair2144 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0008 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair0008 51 53 0 8 0 0 0 0 0 pair_query2144.permutations pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair0008 2144 8 68 1 18 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0
    8 53 21 2 17 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3417 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0484 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 8 0 53 81 2 19 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0532
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 8 51 81 2 17 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3551 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0484 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 0 51 21 2 19 0 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query0051 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0532 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_0075 :
    rowColumnCheck integerGrams directData pair2144 75 = true :=
  row_decoded_column integerGrams directData pair2144 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0075 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair0075 51 53 1 9 0 0 0 0 0 pair_query2144.permutations pair_query0075.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair0075 2144 75 68 1 18 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query0075 holo_map068 holo_dim1 holo_nums1 entry_holo1_0361 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    1 9 53 29 3 11 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3418 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 9 1 53 89 3 13 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3426 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 9 51 89 3 11 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3552 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 9 1 51 29 3 13 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3560 ordered_query0118 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_0141 :
    rowColumnCheck integerGrams directData pair2144 141 = true :=
  row_decoded_column integerGrams directData pair2144 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0141 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair0141 51 53 2 10 0 0 0 0 0 pair_query2144.permutations pair_query0141.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair0141 2144 141 68 1 18 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query0141 holo_map068 holo_dim1 holo_nums1 entry_holo1_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    2 10 53 157 3 11 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3419 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 10 2 53 217 3 13 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3427 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 10 51 217 3 11 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3553 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 2 51 157 3 13 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3561 ordered_query0185 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_0206 :
    rowColumnCheck integerGrams directData pair2144 206 = true :=
  row_decoded_column integerGrams directData pair2144 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0206 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2144 pair0206 51 53 3 11 0 0 0 0 0 pair_query2144.permutations pair_query0206.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2144 pair0206 2144 206 68 1 18 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2144 pair_query0206 holo_map068 holo_dim1 holo_nums1 entry_holo1_0363 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    3 11 53 149 3 11 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3420 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 11 3 53 209 3 13 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3428 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0234 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 11 51 209 3 11 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3554 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 3 51 149 3 13 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3562 ordered_query0252 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0234 (by decide +kernel) )) scalar065_10)

theorem coefficient_2144_0270 :
    rowColumnCheck integerGrams directData pair2144 270 = true :=
  row_decoded_column integerGrams directData pair2144 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0270 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair0270 51 53 4 12 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query2144.permutations
    pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair0270 2144 270 68 1 18 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query2144 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 12 53 17 1 14 6 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3421 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 12 4 53 85 2 18 8 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3429 ordered_query0321 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0512 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 12 51 85 2 19 9 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query3555 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0541 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 12 4 51 17 1 16 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query3563 ordered_query0319
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0644 (by decide +kernel) )) scalar065_11)

theorem coefficient_2144_0333 :
    rowColumnCheck integerGrams directData pair2144 333 = true :=
  row_decoded_column integerGrams directData pair2144 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2144 pair0333 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2144 pair0333 51 53 5 13 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query2144.permutations
    pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData pair2144 pair0333 2144 333 68 1 18 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query2144 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 13 53 25 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3422 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 13 5 53 93 3 12 5 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3430 ordered_query0388 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 13 51 93 3 13 6 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query3556 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0240 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 13 5 51 25 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query3564 ordered_query0386 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
