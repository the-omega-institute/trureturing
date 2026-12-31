/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First056/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First056/ColumnBatches/Batch000.coefficient_2212_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2212_0000 :
    rowColumnCheck integerGrams directData pair2212 0 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0000
      56 56 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2212.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0000
        2212 0 0 0 56 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 0 56
        49 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3752 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2212_0067 :
    rowColumnCheck integerGrams directData pair2212 67 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0067
      56 56 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2212.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0067
        2212 67 0 0 56 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 1 1 56
        57 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3753 ordered_query0123
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2212_0133 :
    rowColumnCheck integerGrams directData pair2212 133 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0133
      56 56 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2212.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0133
        2212 133 0 0 56 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 2 2 56
        185 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3754 ordered_query0190
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2212_0198 :
    rowColumnCheck integerGrams directData pair2212 198 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0198
      56 56 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2212.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0198
        2212 198 0 0 56 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 3 3 56
        177 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3755 ordered_query0257
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2212_0262 :
    rowColumnCheck integerGrams directData pair2212 262 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0262
      56 56 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2212.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0262
        2212 262 0 0 56 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 4 4 56
        53 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3756 ordered_query0324
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2212_0325 :
    rowColumnCheck integerGrams directData pair2212 325 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0325
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0325
      56 56 5 5 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0325
        2212 325 0 0 56 5 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 5 5 56
        61 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3757 ordered_query0391
        mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0387 :
    rowColumnCheck integerGrams directData pair2212 387 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0387
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0387
      56 56 6 6 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0387
        2212 387 0 0 56 6 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 6 6 56
        189 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3758 ordered_query0458
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0448 :
    rowColumnCheck integerGrams directData pair2212 448 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0448
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0448
      56 56 7 7 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0448
        2212 448 0 0 56 7 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 7 7 56
        181 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3759 ordered_query0525
        mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0508 :
    rowColumnCheck integerGrams directData pair2212 508 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0508
      56 56 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2212.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0508
        2212 508 0 0 56 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3760 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 8 8 56
        117 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3760 ordered_query0592
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2212_0567 :
    rowColumnCheck integerGrams directData pair2212 567 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0567
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0567
      56 56 9 9 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0567
        2212 567 0 0 56 9 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 9 9 56
        125 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3761 ordered_query0659
        mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0625 :
    rowColumnCheck integerGrams directData pair2212 625 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0625
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0625
      56 56 10 10 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0625
        2212 625 0 0 56 10 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 10 10 56
        253 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3762 ordered_query0726
        mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0682 :
    rowColumnCheck integerGrams directData pair2212 682 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0682
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0682
      56 56 11 11 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0682
        2212 682 0 0 56 11 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 11 11 56
        245 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3763 ordered_query0793
        mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0738 :
    rowColumnCheck integerGrams directData pair2212 738 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0738
      56 56 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2212.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0738
        2212 738 0 0 56 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3764 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 12 12 56
        113 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3764 ordered_query0860
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2212_0793 :
    rowColumnCheck integerGrams directData pair2212 793 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0793
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0793
      56 56 13 13 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0793
        2212 793 0 0 56 13 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 13 13 56
        121 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3765 ordered_query0927
        mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0847 :
    rowColumnCheck integerGrams directData pair2212 847 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0847
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0847
      56 56 14 14 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0847
        2212 847 0 0 56 14 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 14 14 56
        249 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3766 ordered_query0994
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0900 :
    rowColumnCheck integerGrams directData pair2212 900 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0900
      56 56 15 15 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2212.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0900
        2212 900 0 0 56 15 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 15 15 56
        241 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3767 ordered_query1061
        mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2212_0952 :
    rowColumnCheck integerGrams directData pair2212 952 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair0952
      56 56 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2212.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair0952
        2212 952 0 0 56 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 16 56
        51 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3768 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2212_1003 :
    rowColumnCheck integerGrams directData pair2212 1003 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1003
      56 56 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1003
        2212 1003 0 0 56 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3769 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 17 17 56
        59 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3769 ordered_query1195
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1053 :
    rowColumnCheck integerGrams directData pair2212 1053 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1053
      56 56 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1053
        2212 1053 0 0 56 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 18 18 56
        187 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3770 ordered_query1262
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1102 :
    rowColumnCheck integerGrams directData pair2212 1102 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1102
      56 56 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1102
        2212 1102 0 0 56 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 19 56
        179 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3771 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1150 :
    rowColumnCheck integerGrams directData pair2212 1150 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1150
      56 56 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1150
        2212 1150 0 0 56 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 20 20 56
        55 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3772 ordered_query1396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1197 :
    rowColumnCheck integerGrams directData pair2212 1197 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1197
      56 56 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1197
        2212 1197 0 0 56 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3773 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 21 21 56
        119 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3773 ordered_query1463
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1243 :
    rowColumnCheck integerGrams directData pair2212 1243 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1243
      56 56 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1243
        2212 1243 0 0 56 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 22 22 56
        115 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3774 ordered_query1530
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1288 :
    rowColumnCheck integerGrams directData pair2212 1288 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1288
      56 56 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2212.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1288
        2212 1288 0 0 56 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 23 56
        19 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2212_1332 :
    rowColumnCheck integerGrams directData pair2212 1332 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1332
      56 56 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1332
        2212 1332 0 0 56 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 24 24 56
        27 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3776 ordered_query1664
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1375 :
    rowColumnCheck integerGrams directData pair2212 1375 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1375
      56 56 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1375
        2212 1375 0 0 56 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 25 25 56
        155 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3777 ordered_query1731
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1417 :
    rowColumnCheck integerGrams directData pair2212 1417 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1417
      56 56 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1417
        2212 1417 0 0 56 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3778 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 26 26 56
        147 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3778 ordered_query1798
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1458 :
    rowColumnCheck integerGrams directData pair2212 1458 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1458
      56 56 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1458
        2212 1458 0 0 56 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 27 27 56
        23 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3779 ordered_query1865
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1498 :
    rowColumnCheck integerGrams directData pair2212 1498 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1498
      56 56 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1498
        2212 1498 0 0 56 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 28 28 56
        87 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3780 ordered_query1932
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1537 :
    rowColumnCheck integerGrams directData pair2212 1537 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1537
      56 56 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2212.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1537
        2212 1537 0 0 56 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 29 29 56
        83 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3781 ordered_query1999
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2212_1575 :
    rowColumnCheck integerGrams directData pair2212 1575 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1575
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1575
      56 56 30 30 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2212.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1575
        2212 1575 0 0 56 30 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 30 56
        17 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3782 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2212_1612 :
    rowColumnCheck integerGrams directData pair2212 1612 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1612
      56 56 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1612
        2212 1612 0 0 56 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 31 31 56
        25 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3783 ordered_query2133
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_1648 :
    rowColumnCheck integerGrams directData pair2212 1648 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1648
      56 56 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1648
        2212 1648 0 0 56 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3784 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 32 56
        153 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3784 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2212_1683 :
    rowColumnCheck integerGrams directData pair2212 1683 = true := by
  apply row_decoded_column integerGrams directData pair2212 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2212 pair1683
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2212 pair1683
      56 56 33 33 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2212.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2212 pair1683
        2212 1683 0 0 56 33 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2212 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3785 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 33 56
        145 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3785 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
