/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/ColumnBatches/Batch000.coefficient_2025_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2025_0000 :
    rowColumnCheck integerGrams directData pair2025 0 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0000
      45 45 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2025.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0000
        2025 0 0 0 45 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 0 45
        35 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3015 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2025_0067 :
    rowColumnCheck integerGrams directData pair2025 67 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0067
      45 45 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0067
        2025 67 0 0 45 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 1 45
        43 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3016 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0133 :
    rowColumnCheck integerGrams directData pair2025 133 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0133
      45 45 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0133
        2025 133 0 0 45 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 2 45
        171 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3017 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0198 :
    rowColumnCheck integerGrams directData pair2025 198 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0198
      45 45 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0198
        2025 198 0 0 45 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 3 45
        163 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3018 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0262 :
    rowColumnCheck integerGrams directData pair2025 262 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0262
      45 45 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0262
        2025 262 0 0 45 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 4 45
        39 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3019 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0325 :
    rowColumnCheck integerGrams directData pair2025 325 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0325
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0325
      45 45 5 5 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0325
        2025 325 0 0 45 5 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 5 5 45
        47 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3020 ordered_query0380
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0387 :
    rowColumnCheck integerGrams directData pair2025 387 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0387
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0387
      45 45 6 6 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0387
        2025 387 0 0 45 6 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 6 6 45
        175 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3021 ordered_query0447
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0448 :
    rowColumnCheck integerGrams directData pair2025 448 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0448
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0448
      45 45 7 7 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0448
        2025 448 0 0 45 7 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 7 7 45
        167 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3022 ordered_query0514
        mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0508 :
    rowColumnCheck integerGrams directData pair2025 508 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0508
      45 45 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0508
        2025 508 0 0 45 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 8 45
        103 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3023 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0567 :
    rowColumnCheck integerGrams directData pair2025 567 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0567
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0567
      45 45 9 9 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0567
        2025 567 0 0 45 9 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 9 9 45
        111 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3024 ordered_query0648
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0625 :
    rowColumnCheck integerGrams directData pair2025 625 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0625
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0625
      45 45 10 10 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0625
        2025 625 0 0 45 10 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 10 10 45
        239 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3025 ordered_query0715
        mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0682 :
    rowColumnCheck integerGrams directData pair2025 682 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0682
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0682
      45 45 11 11 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0682
        2025 682 0 0 45 11 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 11 11 45
        231 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3026 ordered_query0782
        mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2025_0738 :
    rowColumnCheck integerGrams directData pair2025 738 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0738
      45 45 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0738
        2025 738 0 0 45 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 12 45
        99 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3027 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0793 :
    rowColumnCheck integerGrams directData pair2025 793 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0793
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0793
      45 45 13 13 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0793
        2025 793 0 0 45 13 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 13 13 45
        107 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3028 ordered_query0916
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0847 :
    rowColumnCheck integerGrams directData pair2025 847 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0847
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0847
      45 45 14 14 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0847
        2025 847 0 0 45 14 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 14 14 45
        235 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3029 ordered_query0983
        mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0900 :
    rowColumnCheck integerGrams directData pair2025 900 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0900
      45 45 15 15 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0900
        2025 900 0 0 45 15 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 15 15 45
        227 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3030 ordered_query1050
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0952 :
    rowColumnCheck integerGrams directData pair2025 952 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0952
      45 45 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2025.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0952
        2025 952 0 0 45 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 16 45
        33 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2025_1003 :
    rowColumnCheck integerGrams directData pair2025 1003 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1003
      45 45 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1003
        2025 1003 0 0 45 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 17 45
        41 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3032 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1053 :
    rowColumnCheck integerGrams directData pair2025 1053 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1053
      45 45 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1053
        2025 1053 0 0 45 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 18 18 45
        169 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3033 ordered_query1251
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1102 :
    rowColumnCheck integerGrams directData pair2025 1102 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1102
      45 45 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1102
        2025 1102 0 0 45 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 19 19 45
        161 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3034 ordered_query1318
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1150 :
    rowColumnCheck integerGrams directData pair2025 1150 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1150
      45 45 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1150
        2025 1150 0 0 45 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 20 45
        37 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1197 :
    rowColumnCheck integerGrams directData pair2025 1197 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1197
      45 45 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1197
        2025 1197 0 0 45 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 21 45
        101 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3036 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1243 :
    rowColumnCheck integerGrams directData pair2025 1243 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1243
      45 45 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1243
        2025 1243 0 0 45 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 22 45
        97 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3037 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1288 :
    rowColumnCheck integerGrams directData pair2025 1288 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1288
      45 45 23 23 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2025.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1288
        2025 1288 0 0 45 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 23 45
        1 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3038 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2025_1332 :
    rowColumnCheck integerGrams directData pair2025 1332 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1332
      45 45 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1332
        2025 1332 0 0 45 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 24 45
        9 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3039 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1375 :
    rowColumnCheck integerGrams directData pair2025 1375 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1375
      45 45 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1375
        2025 1375 0 0 45 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 25 45
        137 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3040 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1417 :
    rowColumnCheck integerGrams directData pair2025 1417 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1417
      45 45 26 26 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1417
        2025 1417 0 0 45 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 26 45
        129 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3041 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1458 :
    rowColumnCheck integerGrams directData pair2025 1458 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1458
      45 45 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1458
        2025 1458 0 0 45 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 27 45
        5 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3042 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1498 :
    rowColumnCheck integerGrams directData pair2025 1498 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1498
      45 45 28 28 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1498
        2025 1498 0 0 45 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 28 45
        69 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3043 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1537 :
    rowColumnCheck integerGrams directData pair2025 1537 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1537
      45 45 29 29 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1537
        2025 1537 0 0 45 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 29 45
        65 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3044 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1575 :
    rowColumnCheck integerGrams directData pair2025 1575 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1575
      45 45 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2025.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1575
        2025 1575 0 0 45 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 30 45
        3 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2025_1612 :
    rowColumnCheck integerGrams directData pair2025 1612 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1612
      45 45 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1612
        2025 1612 0 0 45 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 31 31 45
        11 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3046 ordered_query2122
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1648 :
    rowColumnCheck integerGrams directData pair2025 1648 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1648
      45 45 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1648
        2025 1648 0 0 45 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 32 45
        139 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3047 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1683 :
    rowColumnCheck integerGrams directData pair2025 1683 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1683
      45 45 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1683
        2025 1683 0 0 45 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 33 33 45
        131 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3048 ordered_query2256
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1717 :
    rowColumnCheck integerGrams directData pair2025 1717 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1717
      45 45 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1717
        2025 1717 0 0 45 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 34 45
        7 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3049 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1750 :
    rowColumnCheck integerGrams directData pair2025 1750 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1750
      45 45 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1750
        2025 1750 0 0 45 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 35 45
        71 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3050 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2025_1782 :
    rowColumnCheck integerGrams directData pair2025 1782 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1782
      45 45 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1782
        2025 1782 0 0 45 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 36 45
        67 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3051 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1813 :
    rowColumnCheck integerGrams directData pair2025 1813 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1813
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1813
      45 45 37 37 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2025.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1813
        2025 1813 0 0 45 37 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 37 45
        34 1 17 7 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3052 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0687 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2025_1843 :
    rowColumnCheck integerGrams directData pair2025 1843 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1843
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1843
      45 45 38 38 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1843
        2025 1843 0 0 45 38 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 38 38 45
        42 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3053 ordered_query2591
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1872 :
    rowColumnCheck integerGrams directData pair2025 1872 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1872
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1872
      45 45 39 39 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1872
        2025 1872 0 0 45 39 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 39 45
        170 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3054 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1900 :
    rowColumnCheck integerGrams directData pair2025 1900 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1900
      45 45 40 40 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1900
        2025 1900 0 0 45 40 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 40 45
        162 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3055 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1927 :
    rowColumnCheck integerGrams directData pair2025 1927 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1927
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1927
      45 45 41 41 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1927
        2025 1927 0 0 45 41 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 41 45
        38 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3056 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1953 :
    rowColumnCheck integerGrams directData pair2025 1953 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1953
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1953
      45 45 42 42 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1953
        2025 1953 0 0 45 42 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 42 45
        102 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3057 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1978 :
    rowColumnCheck integerGrams directData pair2025 1978 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1978
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1978
      45 45 43 43 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1978
        2025 1978 0 0 45 43 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 43 45
        98 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3058 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_2002 :
    rowColumnCheck integerGrams directData pair2025 2002 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2002
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2002
      45 45 44 44 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2025.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2002
        2025 2002 0 0 45 44 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 44 45
        32 1 27 37 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3059 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1117 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2025_2025 :
    rowColumnCheck integerGrams directData pair2025 2025 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2025
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2025
      45 45 45 45 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2025.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2025
        2025 2025 0 0 45 45 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 45 45
        0 0 45 45 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3060 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2025_2047 :
    rowColumnCheck integerGrams directData pair2025 2047 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2047
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2047
      45 45 46 46 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2025.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2047
        2025 2047 0 0 45 46 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 46 45
        2 1 27 37 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1117 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2025_2068 :
    rowColumnCheck integerGrams directData pair2025 2068 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2068
      45 45 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2025.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2068
        2025 2068 0 0 45 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 47 45
        50 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2025_2088 :
    rowColumnCheck integerGrams directData pair2025 2088 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2088
      45 45 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2088
        2025 2088 0 0 45 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 48 45
        58 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2107 :
    rowColumnCheck integerGrams directData pair2025 2107 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2107
      45 45 49 49 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2107
        2025 2107 0 0 45 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 49 45
        186 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2125 :
    rowColumnCheck integerGrams directData pair2025 2125 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2125
      45 45 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2125
        2025 2125 0 0 45 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 50 45
        178 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2142 :
    rowColumnCheck integerGrams directData pair2025 2142 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2142
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2142
      45 45 51 51 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2142
        2025 2142 0 0 45 51 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 51 45
        54 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2158 :
    rowColumnCheck integerGrams directData pair2025 2158 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2158
      45 45 52 52 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2158
        2025 2158 0 0 45 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 52 45
        118 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2173 :
    rowColumnCheck integerGrams directData pair2025 2173 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2173
      45 45 53 53 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2173
        2025 2173 0 0 45 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 53 45
        114 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2187 :
    rowColumnCheck integerGrams directData pair2025 2187 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2187
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2187
      45 45 54 54 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2025.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2187
        2025 2187 0 0 45 54 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 54 45
        48 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3069 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2025_2200 :
    rowColumnCheck integerGrams directData pair2025 2200 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2200
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2200
      45 45 55 55 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2025.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2200
        2025 2200 0 0 45 55 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 55 45
        16 1 38 28 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3070 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1548 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2025_2212 :
    rowColumnCheck integerGrams directData pair2025 2212 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2212
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2212
      45 45 56 56 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2025.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2212
        2025 2212 0 0 45 56 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 56 45
        18 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2025_2223 :
    rowColumnCheck integerGrams directData pair2025 2223 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2223
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2223
      45 45 57 57 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2025.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2223
        2025 2223 0 0 45 57 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 57 45
        51 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2025_2233 :
    rowColumnCheck integerGrams directData pair2025 2233 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2233
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2233
      45 45 58 58 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2233
        2025 2233 0 0 45 58 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 58 45
        59 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2242 :
    rowColumnCheck integerGrams directData pair2025 2242 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2242
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2242
      45 45 59 59 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2242
        2025 2242 0 0 45 59 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 59 45
        187 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2025_2250 :
    rowColumnCheck integerGrams directData pair2025 2250 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2250
      45 45 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2250
        2025 2250 0 0 45 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 60 45
        179 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2257 :
    rowColumnCheck integerGrams directData pair2025 2257 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2257
      45 45 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2257
        2025 2257 0 0 45 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 61 45
        55 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2263 :
    rowColumnCheck integerGrams directData pair2025 2263 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2263
      45 45 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2263
        2025 2263 0 0 45 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 62 45
        119 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2268 :
    rowColumnCheck integerGrams directData pair2025 2268 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2268
      45 45 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2268
        2025 2268 0 0 45 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 63 45
        115 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_2272 :
    rowColumnCheck integerGrams directData pair2025 2272 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2272
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2272
      45 45 64 64 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2025.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2272
        2025 2272 0 0 45 64 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 64 45
        49 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2025_2275 :
    rowColumnCheck integerGrams directData pair2025 2275 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2275
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2275
      45 45 65 65 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2025.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2275
        2025 2275 0 0 45 65 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 65 45
        17 1 28 38 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3080 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2025_2277 :
    rowColumnCheck integerGrams directData pair2025 2277 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair2277
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair2277
      45 45 66 66 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2025.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair2277
        2025 2277 0 0 45 66 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 66 45
        19 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3081 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2026_0016 :
    rowColumnCheck integerGrams directData pair2026 16 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair0016
    16 pair_query0016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair0016
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair0016
      45 46 0 16 0
      0 0 0 0
      pair_query2026.permutations pair_query0016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair0016
        2026 16 2 1 17 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query0016
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 16 46
        35 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 0 46
        33 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 16 45
        33 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3082 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 0 45
        35 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2026_0083 :
    rowColumnCheck integerGrams directData pair2026 83 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair0083
    83 pair_query0083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair0083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair0083
      45 46 1 17 0
      0 0 0 0
      pair_query2026.permutations pair_query0083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair0083
        2026 83 2 1 17 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query0083
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 17 46
        43 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3016 ordered_query1185
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 1 46
        41 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3032 ordered_query0113
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 1 17 45
        41 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3083 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 17 1 45
        43 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3099 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2026_0149 :
    rowColumnCheck integerGrams directData pair2026 149 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair0149
    149 pair_query0149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair0149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair0149
      45 46 2 18 0
      0 0 0 0
      pair_query2026.permutations pair_query0149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair0149
        2026 149 2 1 17 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query0149
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 18 46
        171 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3017 ordered_query1252
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 18 2 46
        169 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3033 ordered_query0180
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 2 18 45
        169 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3084 ordered_query1251
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 18 2 45
        171 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3100 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2026_0214 :
    rowColumnCheck integerGrams directData pair2026 214 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair0214
    214 pair_query0214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair0214
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair0214
      45 46 3 19 0
      0 0 0 0
      pair_query2026.permutations pair_query0214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair0214
        2026 214 2 1 17 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query0214
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 19 46
        163 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3018 ordered_query1319
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 19 3 46
        161 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3034 ordered_query0247
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 3 19 45
        161 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3085 ordered_query1318
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 19 3 45
        163 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3101 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2026_0278 :
    rowColumnCheck integerGrams directData pair2026 278 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair0278
    278 pair_query0278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair0278
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair0278
      45 46 4 20 0
      0 0 0 0
      pair_query2026.permutations pair_query0278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair0278
        2026 278 2 1 17 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query0278
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 20 46
        39 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 4 46
        37 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 20 45
        37 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3086 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 4 45
        39 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3102 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2026_0521 :
    rowColumnCheck integerGrams directData pair2026 521 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair0521
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair0521
      45 46 8 21 0
      0 0 0 0
      pair_query2026.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair0521
        2026 521 2 1 17 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 21 46
        103 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query1453
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 8 46
        101 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3036 ordered_query0582
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 8 21 45
        101 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3090 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 21 8 45
        103 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3103 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2026_0748 :
    rowColumnCheck integerGrams directData pair2026 748 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair0748
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair0748
      45 46 12 22 0
      0 0 0 0
      pair_query2026.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair0748
        2026 748 2 1 17 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 22 46
        99 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query1520
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 12 46
        97 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3037 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 22 45
        97 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3094 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 22 12 45
        99 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3104 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2026_1295 :
    rowColumnCheck integerGrams directData pair2026 1295 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair1295
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair1295
      45 46 23 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2026.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair1295
        2026 1295 2 1 17 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 30 46
        1 1 18 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3038 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 23 46
        3 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3045 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 30 45
        3 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3105 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 23 45
        1 1 19 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3112 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0768 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2026_1339 :
    rowColumnCheck integerGrams directData pair2026 1339 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair1339
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair1339
      45 46 24 31 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2026.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair1339
        2026 1339 2 1 17 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 31 46
        9 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3039 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 31 24 46
        11 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3046 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 31 45
        11 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3106 ordered_query2122
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 24 45
        9 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3113 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2026_1382 :
    rowColumnCheck integerGrams directData pair2026 1382 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair1382
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair1382
      45 46 25 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2026.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair1382
        2026 1382 2 1 17 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 32 46
        137 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3040 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 25 46
        139 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3047 ordered_query1721
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 25 32 45
        139 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3107 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 25 45
        137 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3114 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2026_1424 :
    rowColumnCheck integerGrams directData pair2026 1424 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair1424
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair1424
      45 46 26 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2026.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair1424
        2026 1424 2 1 17 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 33 46
        129 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3041 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 33 26 46
        131 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3048 ordered_query1788
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 26 33 45
        131 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3108 ordered_query2256
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 26 45
        129 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3115 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2026_1465 :
    rowColumnCheck integerGrams directData pair2026 1465 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair1465
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair1465
      45 46 27 34 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2026.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair1465
        2026 1465 2 1 17 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 34 46
        5 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3042 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 27 46
        7 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3049 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 34 45
        7 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3109 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 27 45
        5 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3116 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2026_1505 :
    rowColumnCheck integerGrams directData pair2026 1505 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair1505
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair1505
      45 46 28 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2026.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair1505
        2026 1505 2 1 17 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 35 46
        69 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3043 ordered_query2391
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 28 46
        71 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3050 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 35 45
        71 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3110 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 35 28 45
        69 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3117 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2026_1544 :
    rowColumnCheck integerGrams directData pair2026 1544 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair1544
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair1544
      45 46 29 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2026.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair1544
        2026 1544 2 1 17 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 36 46
        65 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3044 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 29 46
        67 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3051 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 36 45
        67 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3111 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 29 45
        65 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3118 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2026_1820 :
    rowColumnCheck integerGrams directData pair2026 1820 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair1820
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair1820
      45 46 37 44 0
      0 0 0 0
      pair_query2026.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair1820
        2026 1820 2 1 17 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 44 46
        34 1 17 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 37 46
        32 1 27 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 44 45
        32 1 17 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0717 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 37 45
        34 1 37 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1487 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2026_2026 :
    rowColumnCheck integerGrams directData pair2026 2026 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair2026
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair2026
      45 46 45 46 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2026.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair2026
        2026 2026 2 1 17 17 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 46 46
        0 0 45 46 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 45 46
        2 1 27 27 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 46 45
        2 1 37 37 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 45 45
        0 0 46 45 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3127 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2026_2075 :
    rowColumnCheck integerGrams directData pair2026 2075 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair2075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair2075
      45 46 47 54 0
      0 0 0 0
      pair_query2026.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair2075
        2026 2075 2 1 17 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 54 46
        50 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 47 46
        48 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 54 45
        48 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3129 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 47 45
        50 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3136 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2026_2201 :
    rowColumnCheck integerGrams directData pair2026 2201 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair2201
    2201 pair_query2201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair2201
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair2201
      45 46 55 56 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2026.permutations pair_query2201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair2201
        2026 2201 2 1 17 18 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query2201
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 56 46
        16 1 38 29 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 55 46
        18 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 56 45
        18 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3137 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 55 45
        16 1 39 28 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1588 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2026_2230 :
    rowColumnCheck integerGrams directData pair2026 2230 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair2230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair2230
      45 46 57 64 0
      0 0 0 0
      pair_query2026.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair2230
        2026 2230 2 1 17 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 64 46
        51 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query4334
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 57 46
        49 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query3865
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 57 64 45
        49 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3139 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 64 57 45
        51 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3146 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2026_2276 :
    rowColumnCheck integerGrams directData pair2026 2276 = true := by
  apply row_decoded_column integerGrams directData pair2026 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2026 pair2276
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2026 pair2276
      45 46 65 66 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2026.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2026 pair2276
        2026 2276 2 1 17 19 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2026 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 66 46
        17 1 28 39 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 65 46
        19 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3081 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 66 45
        19 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3147 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 65 45
        17 1 29 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1198 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2027_0065 :
    rowColumnCheck integerGrams directData pair2027 65 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair0065
    65 pair_query0065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair0065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair0065
      45 47 0 65 0
      0 0 0 0
      pair_query2027.permutations pair_query0065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair0065
        2027 65 50 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query0065
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 65 47
        35 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 0 47
        17 1 28 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 65 45
        17 1 10 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3149 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 0 45
        35 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3214 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1002 :
    rowColumnCheck integerGrams directData pair2027 1002 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1002
    1002 pair_query1002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1002
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1002
      45 47 16 66 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2027.permutations pair_query1002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1002
        2027 1002 50 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1002
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 66 47
        33 2 18 25 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 16 47
        19 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 66 45
        19 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 16 45
        33 2 20 9 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3215 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2027_1322 :
    rowColumnCheck integerGrams directData pair2027 1322 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1322
    1322 pair_query1322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1322
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1322
      45 47 23 57 0
      0 0 0 0
      pair_query2027.permutations pair_query1322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1322
        2027 1322 50 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1322
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 57 47
        1 1 18 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 23 47
        51 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 57 45
        51 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 23 45
        1 1 20 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3206 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1366 :
    rowColumnCheck integerGrams directData pair2027 1366 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1366
    1366 pair_query1366.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1366
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1366
      45 47 24 58 0
      0 0 0 0
      pair_query2027.permutations pair_query1366.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1366
        2027 1366 50 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1366
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 58 47
        9 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 24 47
        59 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 58 45
        59 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 24 45
        9 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1409 :
    rowColumnCheck integerGrams directData pair2027 1409 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1409
    1409 pair_query1409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1409
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1409
      45 47 25 59 0
      0 0 0 0
      pair_query2027.permutations pair_query1409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1409
        2027 1409 50 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1409
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 59 47
        137 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 25 47
        187 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 59 45
        187 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 25 45
        137 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3208 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1451 :
    rowColumnCheck integerGrams directData pair2027 1451 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1451
    1451 pair_query1451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1451
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1451
      45 47 26 60 0
      0 0 0 0
      pair_query2027.permutations pair_query1451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1451
        2027 1451 50 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1451
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 60 47
        129 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 26 47
        179 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 60 45
        179 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 26 45
        129 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1492 :
    rowColumnCheck integerGrams directData pair2027 1492 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1492
    1492 pair_query1492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1492
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1492
      45 47 27 61 0
      0 0 0 0
      pair_query2027.permutations pair_query1492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1492
        2027 1492 50 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1492
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 61 47
        5 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 27 47
        55 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 61 45
        55 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 27 45
        5 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1532 :
    rowColumnCheck integerGrams directData pair2027 1532 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1532
    1532 pair_query1532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1532
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1532
      45 47 28 62 0
      0 0 0 0
      pair_query2027.permutations pair_query1532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1532
        2027 1532 50 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1532
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 62 47
        69 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 28 47
        119 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 62 45
        119 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3177 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 28 45
        69 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3211 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_1571 :
    rowColumnCheck integerGrams directData pair2027 1571 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1571
    1571 pair_query1571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1571
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1571
      45 47 29 63 0
      0 0 0 0
      pair_query2027.permutations pair_query1571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1571
        2027 1571 50 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1571
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 63 47
        65 2 15 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 29 47
        115 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 63 45
        115 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 29 45
        65 2 20 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2027_1609 :
    rowColumnCheck integerGrams directData pair2027 1609 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1609
    1609 pair_query1609.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1609
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1609
      45 47 30 64 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2027.permutations pair_query1609.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1609
        2027 1609 50 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1609
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 64 47
        3 2 18 25 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3045 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 30 47
        49 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 64 45
        49 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3179 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 30 45
        3 2 20 9 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3213 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2027_1831 :
    rowColumnCheck integerGrams directData pair2027 1831 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair1831
    1831 pair_query1831.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair1831
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair1831
      45 47 37 55 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2027.permutations pair_query1831.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair1831
        2027 1831 50 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query1831
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 55 47
        34 1 17 18 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 37 47
        16 1 38 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 55 45
        16 1 20 28 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3186 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 37 45
        34 1 8 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0327 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2027_2014 :
    rowColumnCheck integerGrams directData pair2027 2014 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair2014
    2014 pair_query2014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair2014
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair2014
      45 47 44 56 0
      0 0 0 0
      pair_query2027.permutations pair_query2014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair2014
        2027 2014 50 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query2014
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 56 47
        32 1 27 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 44 47
        18 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 56 45
        18 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 44 45
        32 1 8 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2027_2027 :
    rowColumnCheck integerGrams directData pair2027 2027 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair2027
    2027 pair_query2027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair2027
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair2027
      45 47 45 47 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2027.permutations pair_query2027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair2027
        2027 2027 50 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query2027
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 47 47
        0 0 45 47 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 45 47
        50 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 47 45
        50 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 45 45
        0 0 47 45 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3194 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2027_2055 :
    rowColumnCheck integerGrams directData pair2027 2055 = true := by
  apply row_decoded_column integerGrams directData pair2027 pair2055
    2055 pair_query2055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2027 pair2055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2027 pair2055
      45 47 46 54 0
      0 0 0 0
      pair_query2027.permutations pair_query2055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2027 pair2055
        2027 2055 50 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2027 pair_query2055
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 54 47
        2 1 27 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 46 47
        48 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 54 45
        48 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 46 45
        2 1 8 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0357 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2028_0131 :
    rowColumnCheck integerGrams directData pair2028 131 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair0131
    131 pair_query0131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair0131
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair0131
      45 48 1 65 0
      0 0 0 0
      pair_query2028.permutations pair_query0131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair0131
        2028 131 58 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query0131
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 65 48
        43 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3016 ordered_query4403
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 1 48
        17 1 28 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 65 45
        17 1 11 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3217 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 65 1 45
        43 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3281 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2028_1052 :
    rowColumnCheck integerGrams directData pair2028 1052 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1052
    1052 pair_query1052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1052
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1052
      45 48 17 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2028.permutations pair_query1052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1052
        2028 1052 58 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1052
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 66 48
        41 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3032 ordered_query4470
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 17 48
        19 2 22 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 66 45
        19 2 11 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3233 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 66 17 45
        41 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3282 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2028_1323 :
    rowColumnCheck integerGrams directData pair2028 1323 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1323
    1323 pair_query1323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1323
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1323
      45 48 23 58 0
      0 0 0 0
      pair_query2028.permutations pair_query1323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1323
        2028 1323 58 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1323
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 58 48
        1 1 18 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0751 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 23 48
        59 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 58 45
        59 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3239 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 23 45
        1 1 21 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0848 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2028_1365 :
    rowColumnCheck integerGrams directData pair2028 1365 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1365
    1365 pair_query1365.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1365
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1365
      45 48 24 57 0
      0 0 0 0
      pair_query2028.permutations pair_query1365.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1365
        2028 1365 58 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1365
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 57 48
        9 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 24 48
        51 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1656
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 24 57 45
        51 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3240 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 24 45
        9 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3273 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2028_1410 :
    rowColumnCheck integerGrams directData pair2028 1410 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1410
    1410 pair_query1410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1410
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1410
      45 48 25 60 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2028.permutations pair_query1410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1410
        2028 1410 58 3 7 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1410
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 60 48
        137 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query4068
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 25 48
        179 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query1723
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 25 60 45
        179 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3241 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 60 25 45
        137 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3276 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2028_1450 :
    rowColumnCheck integerGrams directData pair2028 1450 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1450
    1450 pair_query1450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1450
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1450
      45 48 26 59 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2028.permutations pair_query1450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1450
        2028 1450 58 3 7 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1450
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 59 48
        129 2 15 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3041 ordered_query4001
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 26 48
        187 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3074 ordered_query1790
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 26 59 45
        187 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3242 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 59 26 45
        129 2 23 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3275 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2028_1645 :
    rowColumnCheck integerGrams directData pair2028 1645 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1645
    1645 pair_query1645.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1645
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1645
      45 48 31 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2028.permutations pair_query1645.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1645
        2028 1645 58 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1645
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 31 64 48
        11 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3046 ordered_query4336
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 31 48
        49 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2125
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 31 64 45
        49 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3247 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 64 31 45
        11 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3280 ordered_query2122
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2028_1860 :
    rowColumnCheck integerGrams directData pair2028 1860 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair1860
    1860 pair_query1860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair1860
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair1860
      45 48 38 55 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2028.permutations pair_query1860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair1860
        2028 1860 58 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query1860
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 38 55 48
        42 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3053 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 38 48
        16 1 38 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 55 45
        16 1 21 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0868 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 38 45
        42 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3271 ordered_query2591
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2028_2028 :
    rowColumnCheck integerGrams directData pair2028 2028 = true := by
  apply row_decoded_column integerGrams directData pair2028 pair2028
    2028 pair_query2028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2028 pair2028
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2028 pair2028
      45 48 45 48 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2028.permutations pair_query2028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2028 pair2028
        2028 2028 58 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2028 pair_query2028
        holo_map058 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 48 48
        0 0 45 48 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 45 48
        58 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query3063
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 45 48 45
        58 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3261 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 45 45
        0 0 48 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3261 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2029_0196 :
    rowColumnCheck integerGrams directData pair2029 196 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair0196
    196 pair_query0196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair0196
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair0196
      45 49 2 65 0
      0 0 0 0
      pair_query2029.permutations pair_query0196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair0196
        2029 196 186 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query0196
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 65 49
        171 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3017 ordered_query4404
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 2 49
        17 1 28 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 65 45
        17 1 12 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 65 2 45
        171 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3348 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2029_1101 :
    rowColumnCheck integerGrams directData pair2029 1101 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair1101
    1101 pair_query1101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair1101
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair1101
      45 49 18 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2029.permutations pair_query1101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair1101
        2029 1101 186 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query1101
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 18 66 49
        169 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3033 ordered_query4471
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 18 49
        19 2 22 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 66 45
        19 2 12 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 66 18 45
        169 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3349 ordered_query1251
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2029_1324 :
    rowColumnCheck integerGrams directData pair2029 1324 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair1324
    1324 pair_query1324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair1324
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair1324
      45 49 23 59 0
      0 0 0 0
      pair_query2029.permutations pair_query1324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair1324
        2029 1324 186 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query1324
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 59 49
        1 1 18 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 23 49
        187 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 59 45
        187 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 23 45
        1 1 22 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0888 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2029_1368 :
    rowColumnCheck integerGrams directData pair2029 1368 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair1368
    1368 pair_query1368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair1368
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair1368
      45 49 24 60 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2029.permutations pair_query1368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair1368
        2029 1368 186 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query1368
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 60 49
        9 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3039 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 24 49
        179 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3075 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 60 45
        179 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3307 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 24 45
        9 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3343 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2029_1407 :
    rowColumnCheck integerGrams directData pair2029 1407 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair1407
    1407 pair_query1407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair1407
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair1407
      45 49 25 57 0
      0 0 0 0
      pair_query2029.permutations pair_query1407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair1407
        2029 1407 186 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query1407
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 57 49
        137 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 25 49
        51 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 57 45
        51 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 25 45
        137 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2029_1449 :
    rowColumnCheck integerGrams directData pair2029 1449 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair1449
    1449 pair_query1449.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair1449
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair1449
      45 49 26 58 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2029.permutations pair_query1449.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair1449
        2029 1449 186 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query1449
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 58 49
        129 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 26 49
        59 3 15 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 58 45
        59 3 9 16 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 26 45
        129 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2029_1680 :
    rowColumnCheck integerGrams directData pair2029 1680 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair1680
    1680 pair_query1680.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair1680
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair1680
      45 49 32 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2029.permutations pair_query1680.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair1680
        2029 1680 186 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query1680
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 64 49
        139 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3047 ordered_query4337
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 32 49
        49 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 64 45
        49 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3315 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 64 32 45
        139 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3347 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2029_1888 :
    rowColumnCheck integerGrams directData pair2029 1888 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair1888
    1888 pair_query1888.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair1888
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair1888
      45 49 39 55 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2029.permutations pair_query1888.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair1888
        2029 1888 186 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query1888
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 55 49
        170 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3054 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 39 49
        16 1 38 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 55 45
        16 1 22 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 39 45
        170 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3338 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2029_2029 :
    rowColumnCheck integerGrams directData pair2029 2029 = true := by
  apply row_decoded_column integerGrams directData pair2029 pair2029
    2029 pair_query2029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2029 pair2029
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2029 pair2029
      45 49 45 49 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2029.permutations pair_query2029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2029 pair2029
        2029 2029 186 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2029 pair_query2029
        holo_map186 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 49 49
        0 0 45 49 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 45 49
        186 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query3064
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 45 49 45
        186 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3328 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 45 45
        0 0 49 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3328 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2030_0260 :
    rowColumnCheck integerGrams directData pair2030 260 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair0260
    260 pair_query0260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair0260
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair0260
      45 50 3 65 0
      0 0 0 0
      pair_query2030.permutations pair_query0260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair0260
        2030 260 178 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query0260
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 65 50
        163 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3018 ordered_query4405
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 3 50
        17 1 28 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 65 45
        17 1 13 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3353 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 65 3 45
        163 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3415 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2030_1149 :
    rowColumnCheck integerGrams directData pair2030 1149 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair1149
    1149 pair_query1149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair1149
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair1149
      45 50 19 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2030.permutations pair_query1149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair1149
        2030 1149 178 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query1149
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 19 66 50
        161 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3034 ordered_query4472
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 19 50
        19 2 22 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 66 45
        19 2 13 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 66 19 45
        161 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3416 ordered_query1318
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2030_1325 :
    rowColumnCheck integerGrams directData pair2030 1325 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair1325
    1325 pair_query1325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair1325
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair1325
      45 50 23 60 0
      0 0 0 0
      pair_query2030.permutations pair_query1325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair1325
        2030 1325 178 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query1325
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 60 50
        1 1 18 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 23 50
        179 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query1591
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 23 60 45
        179 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3373 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 23 45
        1 1 23 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0928 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2030_1367 :
    rowColumnCheck integerGrams directData pair2030 1367 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair1367
    1367 pair_query1367.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair1367
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair1367
      45 50 24 59 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2030.permutations pair_query1367.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair1367
        2030 1367 178 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query1367
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 59 50
        9 2 15 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 24 50
        187 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query1658
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 24 59 45
        187 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3374 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 24 45
        9 2 23 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3409 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2030_1408 :
    rowColumnCheck integerGrams directData pair2030 1408 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair1408
    1408 pair_query1408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair1408
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair1408
      45 50 25 58 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2030.permutations pair_query1408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair1408
        2030 1408 178 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query1408
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 58 50
        137 2 15 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3040 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 25 50
        59 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3073 ordered_query1725
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 25 58 45
        59 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3375 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 25 45
        137 2 23 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3408 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2030_1448 :
    rowColumnCheck integerGrams directData pair2030 1448 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair1448
    1448 pair_query1448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair1448
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair1448
      45 50 26 57 0
      0 0 0 0
      pair_query2030.permutations pair_query1448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair1448
        2030 1448 178 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query1448
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 57 50
        129 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 26 50
        51 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1792
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 26 57 45
        51 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3376 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 26 45
        129 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2030_1714 :
    rowColumnCheck integerGrams directData pair2030 1714 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair1714
    1714 pair_query1714.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair1714
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair1714
      45 50 33 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2030.permutations pair_query1714.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair1714
        2030 1714 178 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query1714
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 33 64 50
        131 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3048 ordered_query4338
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 33 50
        49 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2261
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 33 64 45
        49 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3383 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 64 33 45
        131 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3414 ordered_query2256
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2030_1915 :
    rowColumnCheck integerGrams directData pair2030 1915 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair1915
    1915 pair_query1915.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair1915
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair1915
      45 50 40 55 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2030.permutations pair_query1915.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair1915
        2030 1915 178 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query1915
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 55 50
        162 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3055 ordered_query3735
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 40 50
        16 1 38 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 55 45
        16 1 23 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0948 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 55 40 45
        162 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3405 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2030_2030 :
    rowColumnCheck integerGrams directData pair2030 2030 = true := by
  apply row_decoded_column integerGrams directData pair2030 pair2030
    2030 pair_query2030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2030 pair2030
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2030 pair2030
      45 50 45 50 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2030.permutations pair_query2030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2030 pair2030
        2030 2030 178 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2030 pair_query2030
        holo_map178 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 50 50
        0 0 45 50 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 45 50
        178 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 50 45
        178 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 45 45
        0 0 50 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3395 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2031_0323 :
    rowColumnCheck integerGrams directData pair2031 323 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair0323
    323 pair_query0323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair0323
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair0323
      45 51 4 65 0
      0 0 0 0
      pair_query2031.permutations pair_query0323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair0323
        2031 323 54 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query0323
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 65 51
        39 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query4406
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 4 51
        17 1 28 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 65 45
        17 1 14 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3421 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 65 4 45
        39 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3482 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2031_1196 :
    rowColumnCheck integerGrams directData pair2031 1196 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair1196
    1196 pair_query1196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair1196
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair1196
      45 51 20 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2031.permutations pair_query1196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair1196
        2031 1196 54 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query1196
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 66 51
        37 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query4473
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 20 51
        19 2 22 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 66 45
        19 2 14 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3437 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 66 20 45
        37 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3483 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2031_1326 :
    rowColumnCheck integerGrams directData pair2031 1326 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair1326
    1326 pair_query1326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair1326
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair1326
      45 51 23 61 0
      0 0 0 0
      pair_query2031.permutations pair_query1326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair1326
        2031 1326 54 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query1326
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 61 51
        1 1 18 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 23 51
        55 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 61 45
        55 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 23 45
        1 1 24 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0968 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2031_1488 :
    rowColumnCheck integerGrams directData pair2031 1488 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair1488
    1488 pair_query1488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair1488
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair1488
      45 51 27 57 0
      0 0 0 0
      pair_query2031.permutations pair_query1488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair1488
        2031 1488 54 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query1488
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 57 51
        5 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 27 51
        51 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 57 45
        51 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 27 45
        5 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3474 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2031_1533 :
    rowColumnCheck integerGrams directData pair2031 1533 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair1533
    1533 pair_query1533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair1533
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair1533
      45 51 28 63 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2031.permutations pair_query1533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair1533
        2031 1533 54 3 7 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query1533
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 63 51
        69 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query4272
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 28 51
        115 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 63 45
        115 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3445 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 63 28 45
        69 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3480 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2031_1570 :
    rowColumnCheck integerGrams directData pair2031 1570 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair1570
    1570 pair_query1570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair1570
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair1570
      45 51 29 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2031.permutations pair_query1570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair1570
        2031 1570 54 3 7 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query1570
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 62 51
        65 2 15 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3044 ordered_query4205
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 29 51
        119 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3077 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 62 45
        119 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3446 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 62 29 45
        65 2 23 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3479 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2031_1747 :
    rowColumnCheck integerGrams directData pair2031 1747 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair1747
    1747 pair_query1747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair1747
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair1747
      45 51 34 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2031.permutations pair_query1747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair1747
        2031 1747 54 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query1747
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 64 51
        7 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3049 ordered_query4339
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 34 51
        49 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2329
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 34 64 45
        49 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3451 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 64 34 45
        7 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3481 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2031_1941 :
    rowColumnCheck integerGrams directData pair2031 1941 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair1941
    1941 pair_query1941.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair1941
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair1941
      45 51 41 55 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2031.permutations pair_query1941.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair1941
        2031 1941 54 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query1941
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 55 51
        38 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query3736
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 41 51
        16 1 38 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 55 45
        16 1 24 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3458 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0988 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 55 41 45
        38 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3472 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2031_2031 :
    rowColumnCheck integerGrams directData pair2031 2031 = true := by
  apply row_decoded_column integerGrams directData pair2031 pair2031
    2031 pair_query2031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2031 pair2031
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2031 pair2031
      45 51 45 51 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2031.permutations pair_query2031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2031 pair2031
        2031 2031 54 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2031 pair_query2031
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 51 51
        0 0 45 51 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 45 51
        54 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query3066
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 45 51 45
        54 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3462 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 45 45
        0 0 51 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3462 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2032_0565 :
    rowColumnCheck integerGrams directData pair2032 565 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair0565
    565 pair_query0565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair0565
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair0565
      45 52 8 65 0
      0 0 0 0
      pair_query2032.permutations pair_query0565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair0565
        2032 565 118 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query0565
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 65 52
        103 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query4407
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 8 52
        17 1 28 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 65 45
        17 1 15 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3492 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 65 8 45
        103 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3549 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2032_1242 :
    rowColumnCheck integerGrams directData pair2032 1242 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair1242
    1242 pair_query1242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair1242
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair1242
      45 52 21 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2032.permutations pair_query1242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair1242
        2032 1242 118 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query1242
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 66 52
        101 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3036 ordered_query4474
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 21 52
        19 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 66 45
        19 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3505 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 66 21 45
        101 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3550 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2032_1327 :
    rowColumnCheck integerGrams directData pair2032 1327 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair1327
    1327 pair_query1327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair1327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair1327
      45 52 23 62 0
      0 0 0 0
      pair_query2032.permutations pair_query1327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair1327
        2032 1327 118 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query1327
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 62 52
        1 1 18 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 23 52
        119 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 62 45
        119 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3507 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 23 45
        1 1 25 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1008 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2032_1494 :
    rowColumnCheck integerGrams directData pair2032 1494 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair1494
    1494 pair_query1494.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair1494
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair1494
      45 52 27 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2032.permutations pair_query1494.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair1494
        2032 1494 118 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query1494
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 63 52
        5 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3042 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 27 52
        115 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3078 ordered_query1861
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 27 63 45
        115 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3511 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 27 45
        5 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3547 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2032_1527 :
    rowColumnCheck integerGrams directData pair2032 1527 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair1527
    1527 pair_query1527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair1527
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair1527
      45 52 28 57 0
      0 0 0 0
      pair_query2032.permutations pair_query1527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair1527
        2032 1527 118 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query1527
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 57 52
        69 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query3871
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 28 52
        51 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 57 45
        51 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3512 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 57 28 45
        69 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3541 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2032_1569 :
    rowColumnCheck integerGrams directData pair2032 1569 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair1569
    1569 pair_query1569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair1569
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair1569
      45 52 29 61 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2032.permutations pair_query1569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair1569
        2032 1569 118 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query1569
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 61 52
        65 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 29 52
        55 3 15 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 61 45
        55 3 9 16 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 29 45
        65 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3545 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2032_1779 :
    rowColumnCheck integerGrams directData pair2032 1779 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair1779
    1779 pair_query1779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair1779
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair1779
      45 52 35 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2032.permutations pair_query1779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair1779
        2032 1779 118 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query1779
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 64 52
        71 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3050 ordered_query4340
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 35 52
        49 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2397
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 35 64 45
        49 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3519 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 64 35 45
        71 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3548 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2032_1966 :
    rowColumnCheck integerGrams directData pair2032 1966 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair1966
    1966 pair_query1966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair1966
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair1966
      45 52 42 55 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2032.permutations pair_query1966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair1966
        2032 1966 118 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query1966
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 55 52
        102 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3057 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 42 52
        16 1 38 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 55 45
        16 1 25 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 42 45
        102 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3539 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2032_2032 :
    rowColumnCheck integerGrams directData pair2032 2032 = true := by
  apply row_decoded_column integerGrams directData pair2032 pair2032
    2032 pair_query2032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2032 pair2032
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2032 pair2032
      45 52 45 52 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2032.permutations pair_query2032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2032 pair2032
        2032 2032 118 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2032 pair_query2032
        holo_map118 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 52 52
        0 0 45 52 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 45 52
        118 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query3067
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 45 52 45
        118 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3529 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 45 45
        0 0 52 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3529 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2033_0791 :
    rowColumnCheck integerGrams directData pair2033 791 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair0791
    791 pair_query0791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair0791
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair0791
      45 53 12 65 0
      0 0 0 0
      pair_query2033.permutations pair_query0791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair0791
        2033 791 114 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query0791
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 65 53
        99 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query4408
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 12 53
        17 1 28 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 65 45
        17 1 16 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 65 12 45
        99 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3616 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2033_1287 :
    rowColumnCheck integerGrams directData pair2033 1287 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair1287
    1287 pair_query1287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair1287
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair1287
      45 53 22 66 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2033.permutations pair_query1287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair1287
        2033 1287 114 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query1287
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 66 53
        97 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3037 ordered_query4475
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 22 53
        19 2 22 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 66 45
        19 2 16 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3573 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 66 22 45
        97 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3617 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2033_1328 :
    rowColumnCheck integerGrams directData pair2033 1328 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair1328
    1328 pair_query1328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair1328
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair1328
      45 53 23 63 0
      0 0 0 0
      pair_query2033.permutations pair_query1328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair1328
        2033 1328 114 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query1328
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 63 53
        1 1 18 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 23 53
        115 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query1594
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 23 63 45
        115 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3574 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 23 45
        1 1 26 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1048 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2033_1493 :
    rowColumnCheck integerGrams directData pair2033 1493 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair1493
    1493 pair_query1493.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair1493
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair1493
      45 53 27 62 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2033.permutations pair_query1493.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair1493
        2033 1493 114 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query1493
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 62 53
        5 2 15 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query4207
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 27 53
        119 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query1862
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 27 62 45
        119 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3578 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 62 27 45
        5 2 23 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3613 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2033_1531 :
    rowColumnCheck integerGrams directData pair2033 1531 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair1531
    1531 pair_query1531.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair1531
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair1531
      45 53 28 61 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2033.permutations pair_query1531.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair1531
        2033 1531 114 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query1531
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 61 53
        69 2 15 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3043 ordered_query4140
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 28 53
        55 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3076 ordered_query1929
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 28 61 45
        55 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3579 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 61 28 45
        69 2 23 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3612 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2033_1565 :
    rowColumnCheck integerGrams directData pair2033 1565 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair1565
    1565 pair_query1565.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair1565
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair1565
      45 53 29 57 0
      0 0 0 0
      pair_query2033.permutations pair_query1565.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair1565
        2033 1565 114 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query1565
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 57 53
        65 2 15 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query3872
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 29 53
        51 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1996
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 29 57 45
        51 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3580 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 57 29 45
        65 2 21 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3608 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2033_1810 :
    rowColumnCheck integerGrams directData pair2033 1810 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair1810
    1810 pair_query1810.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair1810
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair1810
      45 53 36 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2033.permutations pair_query1810.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair1810
        2033 1810 114 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query1810
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 64 53
        67 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3051 ordered_query4341
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 36 53
        49 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2465
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 36 64 45
        49 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3587 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 64 36 45
        67 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3615 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2033_1990 :
    rowColumnCheck integerGrams directData pair2033 1990 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair1990
    1990 pair_query1990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair1990
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair1990
      45 53 43 55 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2033.permutations pair_query1990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair1990
        2033 1990 114 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query1990
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 55 53
        98 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query3738
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 43 53
        16 1 38 36 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 55 45
        16 1 26 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 55 43 45
        98 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3606 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2033_2033 :
    rowColumnCheck integerGrams directData pair2033 2033 = true := by
  apply row_decoded_column integerGrams directData pair2033 pair2033
    2033 pair_query2033.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2033 pair2033
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2033 pair2033
      45 53 45 53 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2033.permutations pair_query2033.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2033 pair2033
        2033 2033 114 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2033 pair_query2033
        holo_map114 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 53 53
        0 0 45 53 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 45 53
        114 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query3068
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 45 53 45
        114 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3596 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 45 45
        0 0 53 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3596 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2034_0066 :
    rowColumnCheck integerGrams directData pair2034 66 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair0066
    66 pair_query0066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair0066
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair0066
      45 54 0 66 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query2034.permutations pair_query0066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair0066
        2034 66 48 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query0066
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 66 54
        35 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3015 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 0 54
        19 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3081 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 66 45
        19 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3618 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 0 45
        35 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3684 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2034_1001 :
    rowColumnCheck integerGrams directData pair2034 1001 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1001
    1001 pair_query1001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1001
      45 54 16 65 0
      0 0 0 0
      pair_query2034.permutations pair_query1001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1001
        2034 1001 48 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1001
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 65 54
        33 2 18 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 16 54
        17 1 28 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 65 45
        17 1 17 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 16 45
        33 2 23 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3683 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2034_1329 :
    rowColumnCheck integerGrams directData pair2034 1329 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1329
    1329 pair_query1329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1329
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1329
      45 54 23 64 0
      0 0 0 0
      pair_query2034.permutations pair_query1329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1329
        2034 1329 48 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1329
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 64 54
        1 1 18 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 23 54
        49 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 64 45
        49 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 23 45
        1 1 27 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1088 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2034_1602 :
    rowColumnCheck integerGrams directData pair2034 1602 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1602
    1602 pair_query1602.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1602
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1602
      45 54 30 57 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query2034.permutations pair_query1602.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1602
        2034 1602 48 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1602
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 57 54
        3 2 18 24 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 30 54
        51 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 57 45
        51 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 30 45
        3 2 21 9 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_2034_1639 :
    rowColumnCheck integerGrams directData pair2034 1639 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1639
    1639 pair_query1639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1639
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1639
      45 54 31 58 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2034.permutations pair_query1639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1639
        2034 1639 48 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1639
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 31 58 54
        11 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3046 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 31 54
        59 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 58 45
        59 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3649 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 31 45
        11 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3676 ordered_query2122
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2034_1675 :
    rowColumnCheck integerGrams directData pair2034 1675 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1675
    1675 pair_query1675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1675
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1675
      45 54 32 59 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2034.permutations pair_query1675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1675
        2034 1675 48 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1675
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 59 54
        139 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3047 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 32 54
        187 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 59 45
        187 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 32 45
        139 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2034_1710 :
    rowColumnCheck integerGrams directData pair2034 1710 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1710
    1710 pair_query1710.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1710
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1710
      45 54 33 60 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2034.permutations pair_query1710.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1710
        2034 1710 48 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1710
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 33 60 54
        131 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3048 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 33 54
        179 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 60 45
        179 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 33 45
        131 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3678 ordered_query2256
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2034_1744 :
    rowColumnCheck integerGrams directData pair2034 1744 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1744
    1744 pair_query1744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1744
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1744
      45 54 34 61 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2034.permutations pair_query1744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1744
        2034 1744 48 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1744
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 61 54
        7 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3049 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 34 54
        55 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 61 45
        55 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3652 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 34 45
        7 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3679 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2034_1777 :
    rowColumnCheck integerGrams directData pair2034 1777 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1777
    1777 pair_query1777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1777
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1777
      45 54 35 62 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2034.permutations pair_query1777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1777
        2034 1777 48 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1777
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 62 54
        71 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3050 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 35 54
        119 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 62 45
        119 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3653 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 35 45
        71 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3680 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2034_1809 :
    rowColumnCheck integerGrams directData pair2034 1809 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1809
    1809 pair_query1809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1809
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1809
      45 54 36 63 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2034.permutations pair_query1809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1809
        2034 1809 48 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1809
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 63 54
        67 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3051 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 36 54
        115 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 63 45
        115 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3654 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 36 45
        67 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2034_1832 :
    rowColumnCheck integerGrams directData pair2034 1832 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair1832
    1832 pair_query1832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair1832
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair1832
      45 54 37 56 0
      0 0 0 0
      pair_query2034.permutations pair_query1832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair1832
        2034 1832 48 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query1832
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 56 54
        34 1 17 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 37 54
        18 2 26 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 56 45
        18 2 21 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 37 45
        34 1 28 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1127 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2034_2013 :
    rowColumnCheck integerGrams directData pair2034 2013 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair2013
    2013 pair_query2013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair2013
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair2013
      45 54 44 55 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2034.permutations pair_query2013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair2013
        2034 2013 48 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query2013
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 55 54
        32 1 27 28 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3059 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 44 54
        16 1 38 37 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3070 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 55 45
        16 1 27 28 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 44 45
        32 1 38 37 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3673 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1557 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2034_2034 :
    rowColumnCheck integerGrams directData pair2034 2034 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair2034
    2034 pair_query2034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair2034
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair2034
      45 54 45 54 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2034.permutations pair_query2034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair2034
        2034 2034 48 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query2034
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 54 54
        0 0 45 54 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 45 54
        48 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 54 45
        48 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 45 45
        0 0 54 45 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3663 (by decide +kernel))
  · exact scalar056_15

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2034_2048 :
    rowColumnCheck integerGrams directData pair2034 2048 = true := by
  apply row_decoded_column integerGrams directData pair2034 pair2048
    2048 pair_query2048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2034 pair2048
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2034 pair2048
      45 54 46 47 0
      0 0 0 0
      pair_query2034.permutations pair_query2048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2034 pair2048
        2034 2048 48 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2034 pair_query2048
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 47 54
        2 1 27 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 46 54
        50 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 47 45
        50 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 46 45
        2 1 18 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0757 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_0057 :
    rowColumnCheck integerGrams directData pair2035 57 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair0057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair0057
      45 55 0 57 0
      0 0 0 0
      pair_query2035.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair0057
        2035 57 16 1 18 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 57 55
        35 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 0 55
        51 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 57 45
        51 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3685 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 0 45
        35 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_0124 :
    rowColumnCheck integerGrams directData pair2035 124 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair0124
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair0124
      45 55 1 58 0
      0 0 0 0
      pair_query2035.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair0124
        2035 124 16 1 18 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 58 55
        43 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3016 ordered_query3941
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 1 55
        59 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 58 45
        59 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 58 1 45
        43 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3743 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_0190 :
    rowColumnCheck integerGrams directData pair2035 190 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair0190
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair0190
      45 55 2 59 0
      0 0 0 0
      pair_query2035.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair0190
        2035 190 16 1 18 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 59 55
        171 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3017 ordered_query4008
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 2 55
        187 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 59 45
        187 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3687 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 59 2 45
        171 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3744 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_0255 :
    rowColumnCheck integerGrams directData pair2035 255 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair0255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair0255
      45 55 3 60 0
      0 0 0 0
      pair_query2035.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair0255
        2035 255 16 1 18 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 60 55
        163 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3018 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 3 55
        179 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 60 45
        179 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3688 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 3 45
        163 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3745 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_0319 :
    rowColumnCheck integerGrams directData pair2035 319 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair0319
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair0319
      45 55 4 61 0
      0 0 0 0
      pair_query2035.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair0319
        2035 319 16 1 18 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 61 55
        39 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 4 55
        55 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 61 45
        55 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 4 45
        39 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_0562 :
    rowColumnCheck integerGrams directData pair2035 562 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair0562
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair0562
      45 55 8 62 0
      0 0 0 0
      pair_query2035.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair0562
        2035 562 16 1 18 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 62 55
        103 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query4209
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 8 55
        119 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query0591
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 8 62 45
        119 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3693 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 62 8 45
        103 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3747 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_0789 :
    rowColumnCheck integerGrams directData pair2035 789 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair0789
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair0789
      45 55 12 63 0
      0 0 0 0
      pair_query2035.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair0789
        2035 789 16 1 18 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 63 55
        99 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query4276
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 12 55
        115 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query0859
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 12 63 45
        115 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3697 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 63 12 45
        99 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3748 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_1000 :
    rowColumnCheck integerGrams directData pair2035 1000 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1000
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1000
      45 55 16 64 0
      0 0 0 0
      pair_query2035.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1000
        2035 1000 16 1 18 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 64 55
        33 2 18 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 16 55
        49 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 64 45
        49 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3701 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 16 45
        33 2 22 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_1330 :
    rowColumnCheck integerGrams directData pair2035 1330 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1330
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1330
      45 55 23 65 0
      0 0 0 0
      pair_query2035.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1330
        2035 1330 16 1 18 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 65 55
        1 1 18 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 23 55
        17 1 28 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 65 45
        17 1 18 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 23 45
        1 1 28 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_1611 :
    rowColumnCheck integerGrams directData pair2035 1611 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1611
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1611
      45 55 30 66 0
      0 0 0 0
      pair_query2035.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1611
        2035 1611 16 1 18 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 66 55
        3 2 18 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 30 55
        19 2 22 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 66 45
        19 2 18 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 30 45
        3 2 22 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3751 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2035_1823 :
    rowColumnCheck integerGrams directData pair2035 1823 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1823
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1823
      45 55 37 47 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2035.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1823
        2035 1823 16 1 18 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 47 55
        34 1 17 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3052 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 37 55
        50 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3062 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 47 45
        50 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3722 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 37 45
        34 1 18 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3732 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0727 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2035_1853 :
    rowColumnCheck integerGrams directData pair2035 1853 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1853
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1853
      45 55 38 48 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2035.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1853
        2035 1853 16 1 18 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 38 48 55
        42 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3053 ordered_query3271
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 38 55
        58 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3063 ordered_query2601
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 38 48 45
        58 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3723 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 48 38 45
        42 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3733 ordered_query2591
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2035_1882 :
    rowColumnCheck integerGrams directData pair2035 1882 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1882
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1882
      45 55 39 49 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2035.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1882
        2035 1882 16 1 18 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 49 55
        170 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3054 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 39 55
        186 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3064 ordered_query2668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 39 49 45
        186 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3724 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 39 45
        170 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3734 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2035_1910 :
    rowColumnCheck integerGrams directData pair2035 1910 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1910
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1910
      45 55 40 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2035.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1910
        2035 1910 16 1 18 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 50 55
        162 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3055 ordered_query3405
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 40 55
        178 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3065 ordered_query2735
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 40 50 45
        178 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3725 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 50 40 45
        162 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3735 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2035_1937 :
    rowColumnCheck integerGrams directData pair2035 1937 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1937
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1937
      45 55 41 51 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2035.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1937
        2035 1937 16 1 18 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 51 55
        38 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3056 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 41 55
        54 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3066 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 51 45
        54 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3726 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 41 45
        38 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3736 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2035_1963 :
    rowColumnCheck integerGrams directData pair2035 1963 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1963
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1963
      45 55 42 52 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2035.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1963
        2035 1963 16 1 18 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 52 55
        102 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3057 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 42 55
        118 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3067 ordered_query2869
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 42 52 45
        118 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3727 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 42 45
        102 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3737 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2035_1988 :
    rowColumnCheck integerGrams directData pair2035 1988 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair1988
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair1988
      45 55 43 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2035.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair1988
        2035 1988 16 1 18 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 53 55
        98 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3058 ordered_query3606
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 43 55
        114 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3068 ordered_query2936
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 43 53 45
        114 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3728 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 53 43 45
        98 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3738 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2035_2012 :
    rowColumnCheck integerGrams directData pair2035 2012 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair2012
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair2012
      45 55 44 54 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2035.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair2012
        2035 2012 16 1 18 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 54 55
        32 1 27 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 44 55
        48 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3069 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 54 45
        48 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3729 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 44 45
        32 1 28 37 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1157 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2035_2035 :
    rowColumnCheck integerGrams directData pair2035 2035 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair2035
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair2035
      45 55 45 55 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2035.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair2035
        2035 2035 16 1 18 18 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 55 55
        0 0 45 55 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 45 55
        16 1 38 38 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 55 45
        16 1 28 28 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 45 45
        0 0 55 45 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3730 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2035_2057 :
    rowColumnCheck integerGrams directData pair2035 2057 = true := by
  apply row_decoded_column integerGrams directData pair2035 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2035 pair2057
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2035 pair2057
      45 55 46 56 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2035.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2035 pair2057
        2035 2057 16 1 18 19 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2035 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 56 55
        2 1 27 38 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 46 55
        18 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 56 45
        18 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3731 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 46 45
        2 1 28 37 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1157 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2036_0064 :
    rowColumnCheck integerGrams directData pair2036 64 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair0064
    64 pair_query0064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair0064
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair0064
      45 56 0 64 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query2036.permutations pair_query0064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair0064
        2036 64 18 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query0064
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 64 56
        35 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 0 56
        49 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 64 45
        49 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3752 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 0 45
        35 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3816 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_2036_0993 :
    rowColumnCheck integerGrams directData pair2036 993 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair0993
    993 pair_query0993.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair0993
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair0993
      45 56 16 57 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query2036.permutations pair_query0993.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair0993
        2036 993 18 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query0993
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 57 56
        33 2 18 24 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3031 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 16 56
        51 2 21 8 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3072 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 57 45
        51 2 19 24 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3768 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 16 45
        33 2 21 9 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3809 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_2036_1044 :
    rowColumnCheck integerGrams directData pair2036 1044 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1044
    1044 pair_query1044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1044
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1044
      45 56 17 58 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2036.permutations pair_query1044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1044
        2036 1044 18 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1044
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 58 56
        41 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3032 ordered_query3942
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 17 56
        59 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3073 ordered_query1195
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 17 58 45
        59 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3769 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 58 17 45
        41 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3810 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2036_1094 :
    rowColumnCheck integerGrams directData pair2036 1094 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1094
    1094 pair_query1094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1094
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1094
      45 56 18 59 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2036.permutations pair_query1094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1094
        2036 1094 18 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1094
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 18 59 56
        169 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3033 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 18 56
        187 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3074 ordered_query1262
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 18 59 45
        187 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3770 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 18 45
        169 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3811 ordered_query1251
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2036_1143 :
    rowColumnCheck integerGrams directData pair2036 1143 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1143
    1143 pair_query1143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1143
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1143
      45 56 19 60 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2036.permutations pair_query1143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1143
        2036 1143 18 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1143
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 19 60 56
        161 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3034 ordered_query4076
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 19 56
        179 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3075 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 60 45
        179 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3771 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 60 19 45
        161 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3812 ordered_query1318
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2036_1191 :
    rowColumnCheck integerGrams directData pair2036 1191 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1191
    1191 pair_query1191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1191
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1191
      45 56 20 61 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2036.permutations pair_query1191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1191
        2036 1191 18 2 13 5 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1191
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 61 56
        37 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3035 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 20 56
        55 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3076 ordered_query1396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 20 61 45
        55 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3772 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 20 45
        37 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3813 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2036_1238 :
    rowColumnCheck integerGrams directData pair2036 1238 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1238
    1238 pair_query1238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1238
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1238
      45 56 21 62 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2036.permutations pair_query1238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1238
        2036 1238 18 2 13 6 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1238
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 62 56
        101 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3036 ordered_query4210
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 21 56
        119 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3077 ordered_query1463
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 21 62 45
        119 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3773 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 62 21 45
        101 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3814 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2036_1284 :
    rowColumnCheck integerGrams directData pair2036 1284 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1284
    1284 pair_query1284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1284
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1284
      45 56 22 63 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2036.permutations pair_query1284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1284
        2036 1284 18 2 13 7 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1284
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 63 56
        97 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3037 ordered_query4277
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 22 56
        115 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3078 ordered_query1530
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 22 63 45
        115 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3774 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 63 22 45
        97 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3815 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2036_1331 :
    rowColumnCheck integerGrams directData pair2036 1331 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1331
    1331 pair_query1331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1331
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1331
      45 56 23 66 0
      0 0 0 0
      pair_query2036.permutations pair_query1331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1331
        2036 1331 18 2 13 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1331
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 66 56
        1 1 18 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 23 56
        19 2 22 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 66 45
        19 2 19 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 23 45
        1 1 29 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1168 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2036_1610 :
    rowColumnCheck integerGrams directData pair2036 1610 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1610
    1610 pair_query1610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1610
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1610
      45 56 30 65 0
      0 0 0 0
      pair_query2036.permutations pair_query1610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1610
        2036 1610 18 2 13 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1610
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 65 56
        3 2 18 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 30 56
        17 1 28 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 65 45
        17 1 19 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3782 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0798 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 30 45
        3 2 23 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2036_1830 :
    rowColumnCheck integerGrams directData pair2036 1830 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair1830
    1830 pair_query1830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair1830
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair1830
      45 56 37 54 0
      0 0 0 0
      pair_query2036.permutations pair_query1830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair1830
        2036 1830 18 2 13 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query1830
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 54 56
        34 1 17 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 37 56
        48 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2535
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 37 54 45
        48 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3789 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 37 45
        34 1 38 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1527 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2036_2005 :
    rowColumnCheck integerGrams directData pair2036 2005 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair2005
    2005 pair_query2005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair2005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair2005
      45 56 44 47 0
      0 0 0 0
      pair_query2036.permutations pair_query2005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair2005
        2036 2005 18 2 13 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query2005
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 47 56
        32 1 27 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 44 56
        50 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 47 45
        50 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3796 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 44 45
        32 1 18 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3799 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0757 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2036_2036 :
    rowColumnCheck integerGrams directData pair2036 2036 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair2036
    2036 pair_query2036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair2036
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair2036
      45 56 45 56 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2036.permutations pair_query2036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair2036
        2036 2036 18 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query2036
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 56 56
        0 0 45 56 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 45 56
        18 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 56 45
        18 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3797 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 45 45
        0 0 56 45 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3797 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2036_2056 :
    rowColumnCheck integerGrams directData pair2036 2056 = true := by
  apply row_decoded_column integerGrams directData pair2036 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2036 pair2056
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2036 pair2056
      45 56 46 55 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2036.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2036 pair2056
        2036 2056 18 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2036 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 55 56
        2 1 27 28 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 46 56
        16 1 38 39 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3070 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 55 45
        16 1 29 28 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 46 45
        2 1 38 37 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3807 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1557 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2037_0055 :
    rowColumnCheck integerGrams directData pair2037 55 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair0055
    55 pair_query0055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair0055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair0055
      45 57 0 55 0
      0 0 0 0
      pair_query2037.permutations pair_query0055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair0055
        2037 55 51 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query0055
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 55 57
        35 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 0 57
        16 1 38 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 55 45
        16 1 10 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 0 45
        35 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2037_0992 :
    rowColumnCheck integerGrams directData pair2037 992 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair0992
    992 pair_query0992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair0992
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair0992
      45 57 16 56 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2037.permutations pair_query0992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair0992
        2037 992 51 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query0992
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 56 57
        33 2 18 21 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3031 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 16 57
        18 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 56 45
        18 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3835 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 16 45
        33 2 24 9 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3875 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2037_1312 :
    rowColumnCheck integerGrams directData pair2037 1312 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1312
    1312 pair_query1312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1312
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1312
      45 57 23 47 0
      0 0 0 0
      pair_query2037.permutations pair_query1312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1312
        2037 1312 51 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1312
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 47 57
        1 1 18 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 23 57
        50 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 47 45
        50 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 23 45
        1 1 30 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1208 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1356 :
    rowColumnCheck integerGrams directData pair2037 1356 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1356
    1356 pair_query1356.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1356
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1356
      45 57 24 48 0
      0 0 0 0
      pair_query2037.permutations pair_query1356.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1356
        2037 1356 51 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1356
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 48 57
        9 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 24 57
        58 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 48 45
        58 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3843 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 24 45
        9 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1399 :
    rowColumnCheck integerGrams directData pair2037 1399 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1399
    1399 pair_query1399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1399
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1399
      45 57 25 49 0
      0 0 0 0
      pair_query2037.permutations pair_query1399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1399
        2037 1399 51 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1399
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 49 57
        137 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 25 57
        186 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 49 45
        186 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 25 45
        137 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1441 :
    rowColumnCheck integerGrams directData pair2037 1441 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1441
    1441 pair_query1441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1441
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1441
      45 57 26 50 0
      0 0 0 0
      pair_query2037.permutations pair_query1441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1441
        2037 1441 51 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1441
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 50 57
        129 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 26 57
        178 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 50 45
        178 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 26 45
        129 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1482 :
    rowColumnCheck integerGrams directData pair2037 1482 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1482
    1482 pair_query1482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1482
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1482
      45 57 27 51 0
      0 0 0 0
      pair_query2037.permutations pair_query1482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1482
        2037 1482 51 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1482
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 51 57
        5 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 27 57
        54 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 51 45
        54 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3846 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 27 45
        5 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1522 :
    rowColumnCheck integerGrams directData pair2037 1522 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1522
    1522 pair_query1522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1522
      45 57 28 52 0
      0 0 0 0
      pair_query2037.permutations pair_query1522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1522
        2037 1522 51 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1522
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 52 57
        69 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 28 57
        118 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 52 45
        118 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3847 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 28 45
        69 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1561 :
    rowColumnCheck integerGrams directData pair2037 1561 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1561
    1561 pair_query1561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1561
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1561
      45 57 29 53 0
      0 0 0 0
      pair_query2037.permutations pair_query1561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1561
        2037 1561 51 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1561
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 53 57
        65 2 15 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 29 57
        114 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 53 45
        114 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3848 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 29 45
        65 2 24 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_1599 :
    rowColumnCheck integerGrams directData pair2037 1599 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1599
    1599 pair_query1599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1599
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1599
      45 57 30 54 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2037.permutations pair_query1599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1599
        2037 1599 51 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1599
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 54 57
        3 2 18 21 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 30 57
        48 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 54 45
        48 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 30 45
        3 2 24 9 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2037_1841 :
    rowColumnCheck integerGrams directData pair2037 1841 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair1841
    1841 pair_query1841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair1841
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair1841
      45 57 37 65 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2037.permutations pair_query1841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair1841
        2037 1841 51 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query1841
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 65 57
        34 1 17 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 37 57
        17 1 28 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 65 45
        17 1 30 38 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 37 45
        34 1 9 7 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0367 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2037_2024 :
    rowColumnCheck integerGrams directData pair2037 2024 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair2024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair2024
      45 57 44 66 0
      0 0 0 0
      pair_query2037.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair2024
        2037 2024 51 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 66 57
        32 1 27 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 44 57
        19 2 22 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 66 45
        19 2 24 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 44 45
        32 1 9 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0397 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2037_2037 :
    rowColumnCheck integerGrams directData pair2037 2037 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair2037
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair2037
      45 57 45 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2037.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair2037
        2037 2037 51 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 57 57
        0 0 45 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 45 57
        51 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 57 45
        51 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 45 45
        0 0 57 45 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3864 (by decide +kernel))
  · exact scalar056_14

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2037_2065 :
    rowColumnCheck integerGrams directData pair2037 2065 = true := by
  apply row_decoded_column integerGrams directData pair2037 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2037 pair2065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2037 pair2065
      45 57 46 64 0
      0 0 0 0
      pair_query2037.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2037 pair2065
        2037 2065 51 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2037 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 64 57
        2 1 27 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 46 57
        49 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 64 45
        49 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 46 45
        2 1 9 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0397 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2038_0121 :
    rowColumnCheck integerGrams directData pair2038 121 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair0121
    121 pair_query0121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair0121
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair0121
      45 58 1 55 0
      0 0 0 0
      pair_query2038.permutations pair_query0121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair0121
        2038 121 59 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query0121
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 55 58
        43 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3016 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 1 58
        16 1 38 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1521 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 55 45
        16 1 11 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 1 45
        43 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2038_1042 :
    rowColumnCheck integerGrams directData pair2038 1042 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1042
    1042 pair_query1042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1042
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1042
      45 58 17 56 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2038.permutations pair_query1042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1042
        2038 1042 59 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1042
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 56 58
        41 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3032 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 17 58
        18 2 26 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 56 45
        18 2 11 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3903 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 17 45
        41 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3942 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2038_1313 :
    rowColumnCheck integerGrams directData pair2038 1313 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1313
    1313 pair_query1313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1313
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1313
      45 58 23 48 0
      0 0 0 0
      pair_query2038.permutations pair_query1313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1313
        2038 1313 59 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1313
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 48 58
        1 1 18 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 23 58
        58 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query1599
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 23 48 45
        58 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3909 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 23 45
        1 1 31 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1248 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2038_1355 :
    rowColumnCheck integerGrams directData pair2038 1355 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1355
    1355 pair_query1355.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1355
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1355
      45 58 24 47 0
      0 0 0 0
      pair_query2038.permutations pair_query1355.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1355
        2038 1355 59 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1355
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 47 58
        9 2 15 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 24 58
        50 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 47 45
        50 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 24 45
        9 2 25 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2038_1400 :
    rowColumnCheck integerGrams directData pair2038 1400 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1400
    1400 pair_query1400.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1400
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1400
      45 58 25 50 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2038.permutations pair_query1400.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1400
        2038 1400 59 3 8 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1400
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 50 58
        137 2 15 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3040 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 25 58
        178 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3065 ordered_query1733
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 25 50 45
        178 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3911 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 25 45
        137 2 26 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3936 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2038_1440 :
    rowColumnCheck integerGrams directData pair2038 1440 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1440
    1440 pair_query1440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1440
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1440
      45 58 26 49 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2038.permutations pair_query1440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1440
        2038 1440 59 3 8 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1440
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 49 58
        129 2 15 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 26 58
        186 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query1800
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 26 49 45
        186 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3912 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 26 45
        129 2 27 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2038_1635 :
    rowColumnCheck integerGrams directData pair2038 1635 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1635
    1635 pair_query1635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1635
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1635
      45 58 31 54 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2038.permutations pair_query1635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1635
        2038 1635 59 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1635
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 31 54 58
        11 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3046 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 31 58
        48 2 26 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 54 45
        48 2 11 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 31 45
        11 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3940 ordered_query2122
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2038_1870 :
    rowColumnCheck integerGrams directData pair2038 1870 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair1870
    1870 pair_query1870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair1870
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair1870
      45 58 38 65 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2038.permutations pair_query1870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair1870
        2038 1870 59 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query1870
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 38 65 58
        42 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3053 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 38 58
        17 1 28 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 65 45
        17 1 31 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 38 45
        42 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3951 ordered_query2591
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2038_2038 :
    rowColumnCheck integerGrams directData pair2038 2038 = true := by
  apply row_decoded_column integerGrams directData pair2038 pair2038
    2038 pair_query2038.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2038 pair2038
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2038 pair2038
      45 58 45 58 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2038.permutations pair_query2038.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2038 pair2038
        2038 2038 59 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2038 pair_query2038
        holo_map059 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 58 58
        0 0 45 58 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 45 58
        59 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3073 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 58 45
        59 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 45 45
        0 0 58 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3931 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2039_0186 :
    rowColumnCheck integerGrams directData pair2039 186 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair0186
    186 pair_query0186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair0186
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair0186
      45 59 2 55 0
      0 0 0 0
      pair_query2039.permutations pair_query0186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair0186
        2039 186 187 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query0186
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 55 59
        171 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3017 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 2 59
        16 1 38 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 55 45
        16 1 12 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 2 45
        171 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4008 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2039_1091 :
    rowColumnCheck integerGrams directData pair2039 1091 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair1091
    1091 pair_query1091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair1091
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair1091
      45 59 18 56 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2039.permutations pair_query1091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair1091
        2039 1091 187 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query1091
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 18 56 59
        169 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3033 ordered_query3811
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 18 59
        18 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 56 45
        18 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3971 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 56 18 45
        169 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4009 ordered_query1251
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2039_1314 :
    rowColumnCheck integerGrams directData pair2039 1314 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair1314
    1314 pair_query1314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair1314
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair1314
      45 59 23 49 0
      0 0 0 0
      pair_query2039.permutations pair_query1314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair1314
        2039 1314 187 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query1314
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 49 59
        1 1 18 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 23 59
        186 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 49 45
        186 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3976 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 23 45
        1 1 32 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2039_1358 :
    rowColumnCheck integerGrams directData pair2039 1358 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair1358
    1358 pair_query1358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair1358
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair1358
      45 59 24 50 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2039.permutations pair_query1358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair1358
        2039 1358 187 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query1358
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 50 59
        9 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 24 59
        178 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 50 45
        178 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 24 45
        9 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2039_1397 :
    rowColumnCheck integerGrams directData pair2039 1397 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair1397
    1397 pair_query1397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair1397
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair1397
      45 59 25 47 0
      0 0 0 0
      pair_query2039.permutations pair_query1397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair1397
        2039 1397 187 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query1397
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 47 59
        137 2 15 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 25 59
        50 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 47 45
        50 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3978 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 25 45
        137 2 25 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2039_1439 :
    rowColumnCheck integerGrams directData pair2039 1439 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair1439
    1439 pair_query1439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair1439
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair1439
      45 59 26 48 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2039.permutations pair_query1439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair1439
        2039 1439 187 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query1439
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 48 59
        129 2 15 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3041 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 26 59
        58 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3063 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 48 45
        58 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3979 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 26 45
        129 2 26 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4001 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2039_1670 :
    rowColumnCheck integerGrams directData pair2039 1670 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair1670
    1670 pair_query1670.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair1670
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair1670
      45 59 32 54 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2039.permutations pair_query1670.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair1670
        2039 1670 187 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query1670
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 54 59
        139 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3047 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 32 59
        48 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 54 45
        48 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 32 45
        139 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4007 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2039_1898 :
    rowColumnCheck integerGrams directData pair2039 1898 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair1898
    1898 pair_query1898.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair1898
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair1898
      45 59 39 65 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2039.permutations pair_query1898.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair1898
        2039 1898 187 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query1898
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 65 59
        170 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3054 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 39 59
        17 1 28 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 65 45
        17 1 32 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 39 45
        170 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4018 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2039_2039 :
    rowColumnCheck integerGrams directData pair2039 2039 = true := by
  apply row_decoded_column integerGrams directData pair2039 pair2039
    2039 pair_query2039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2039 pair2039
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2039 pair2039
      45 59 45 59 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2039.permutations pair_query2039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2039 pair2039
        2039 2039 187 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2039 pair_query2039
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 59 59
        0 0 45 59 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 45 59
        187 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 59 45
        187 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 45 45
        0 0 59 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3998 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2040_0250 :
    rowColumnCheck integerGrams directData pair2040 250 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair0250
    250 pair_query0250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair0250
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair0250
      45 60 3 55 0
      0 0 0 0
      pair_query2040.permutations pair_query0250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair0250
        2040 250 179 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query0250
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 55 60
        163 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3018 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 3 60
        16 1 38 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 55 45
        16 1 13 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 3 45
        163 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2040_1139 :
    rowColumnCheck integerGrams directData pair2040 1139 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair1139
    1139 pair_query1139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair1139
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair1139
      45 60 19 56 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2040.permutations pair_query1139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair1139
        2040 1139 179 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query1139
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 19 56 60
        161 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3034 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 19 60
        18 2 26 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 56 45
        18 2 13 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4039 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 19 45
        161 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4076 ordered_query1318
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2040_1315 :
    rowColumnCheck integerGrams directData pair2040 1315 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair1315
    1315 pair_query1315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair1315
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair1315
      45 60 23 50 0
      0 0 0 0
      pair_query2040.permutations pair_query1315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair1315
        2040 1315 179 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query1315
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 50 60
        1 1 18 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 23 60
        178 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 50 45
        178 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4043 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 23 45
        1 1 33 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1328 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2040_1357 :
    rowColumnCheck integerGrams directData pair2040 1357 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair1357
    1357 pair_query1357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair1357
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair1357
      45 60 24 49 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2040.permutations pair_query1357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair1357
        2040 1357 179 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query1357
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 49 60
        9 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3039 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 24 60
        186 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3064 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 49 45
        186 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4044 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 24 45
        9 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4069 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2040_1398 :
    rowColumnCheck integerGrams directData pair2040 1398 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair1398
    1398 pair_query1398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair1398
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair1398
      45 60 25 48 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2040.permutations pair_query1398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair1398
        2040 1398 179 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query1398
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 48 60
        137 2 15 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 25 60
        58 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query1735
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 25 48 45
        58 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4045 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 25 45
        137 2 27 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2040_1438 :
    rowColumnCheck integerGrams directData pair2040 1438 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair1438
    1438 pair_query1438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair1438
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair1438
      45 60 26 47 0
      0 0 0 0
      pair_query2040.permutations pair_query1438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair1438
        2040 1438 179 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query1438
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 47 60
        129 2 15 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 26 60
        50 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 47 45
        50 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4046 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 26 45
        129 2 25 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2040_1704 :
    rowColumnCheck integerGrams directData pair2040 1704 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair1704
    1704 pair_query1704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair1704
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair1704
      45 60 33 54 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2040.permutations pair_query1704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair1704
        2040 1704 179 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query1704
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 33 54 60
        131 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3048 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 33 60
        48 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 54 45
        48 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 33 45
        131 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query2256
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2040_1925 :
    rowColumnCheck integerGrams directData pair2040 1925 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair1925
    1925 pair_query1925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair1925
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair1925
      45 60 40 65 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2040.permutations pair_query1925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair1925
        2040 1925 179 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query1925
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 65 60
        162 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3055 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 40 60
        17 1 28 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 65 45
        17 1 33 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 40 45
        162 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4085 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2040_2040 :
    rowColumnCheck integerGrams directData pair2040 2040 = true := by
  apply row_decoded_column integerGrams directData pair2040 pair2040
    2040 pair_query2040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2040 pair2040
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2040 pair2040
      45 60 45 60 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2040.permutations pair_query2040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2040 pair2040
        2040 2040 179 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2040 pair_query2040
        holo_map179 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 60 60
        0 0 45 60 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 45 60
        179 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3075 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 60 45
        179 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 45 45
        0 0 60 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4065 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2041_0313 :
    rowColumnCheck integerGrams directData pair2041 313 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair0313
    313 pair_query0313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair0313
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair0313
      45 61 4 55 0
      0 0 0 0
      pair_query2041.permutations pair_query0313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair0313
        2041 313 55 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query0313
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 55 61
        39 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 4 61
        16 1 38 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 55 45
        16 1 14 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 4 45
        39 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4142 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2041_1186 :
    rowColumnCheck integerGrams directData pair2041 1186 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair1186
    1186 pair_query1186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair1186
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair1186
      45 61 20 56 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2041.permutations pair_query1186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair1186
        2041 1186 55 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query1186
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 56 61
        37 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3035 ordered_query3813
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 20 61
        18 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 56 45
        18 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4107 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 56 20 45
        37 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4143 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2041_1316 :
    rowColumnCheck integerGrams directData pair2041 1316 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair1316
    1316 pair_query1316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair1316
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair1316
      45 61 23 51 0
      0 0 0 0
      pair_query2041.permutations pair_query1316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair1316
        2041 1316 55 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query1316
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 51 61
        1 1 18 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 23 61
        54 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 51 45
        54 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4110 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 23 45
        1 1 34 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1368 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2041_1478 :
    rowColumnCheck integerGrams directData pair2041 1478 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair1478
    1478 pair_query1478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair1478
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair1478
      45 61 27 47 0
      0 0 0 0
      pair_query2041.permutations pair_query1478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair1478
        2041 1478 55 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query1478
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 47 61
        5 2 15 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 27 61
        50 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 47 45
        50 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 27 45
        5 2 25 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2041_1523 :
    rowColumnCheck integerGrams directData pair2041 1523 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair1523
    1523 pair_query1523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair1523
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair1523
      45 61 28 53 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2041.permutations pair_query1523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair1523
        2041 1523 55 3 8 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query1523
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 53 61
        69 2 15 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3043 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 28 61
        114 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3068 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 53 45
        114 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4115 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 28 45
        69 2 26 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4140 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2041_1560 :
    rowColumnCheck integerGrams directData pair2041 1560 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair1560
    1560 pair_query1560.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair1560
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair1560
      45 61 29 52 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2041.permutations pair_query1560.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair1560
        2041 1560 55 3 8 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query1560
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 52 61
        65 2 15 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 29 61
        118 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 52 45
        118 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 29 45
        65 2 27 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2041_1737 :
    rowColumnCheck integerGrams directData pair2041 1737 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair1737
    1737 pair_query1737.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair1737
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair1737
      45 61 34 54 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2041.permutations pair_query1737.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair1737
        2041 1737 55 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query1737
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 54 61
        7 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3049 ordered_query3679
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 34 61
        48 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 54 45
        48 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 54 34 45
        7 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4141 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2041_1951 :
    rowColumnCheck integerGrams directData pair2041 1951 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair1951
    1951 pair_query1951.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair1951
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair1951
      45 61 41 65 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2041.permutations pair_query1951.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair1951
        2041 1951 55 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query1951
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 65 61
        38 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 41 61
        17 1 28 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 65 45
        17 1 34 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 41 45
        38 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2041_2041 :
    rowColumnCheck integerGrams directData pair2041 2041 = true := by
  apply row_decoded_column integerGrams directData pair2041 pair2041
    2041 pair_query2041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2041 pair2041
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2041 pair2041
      45 61 45 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2041.permutations pair_query2041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2041 pair2041
        2041 2041 55 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2041 pair_query2041
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 61 61
        0 0 45 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 45 61
        55 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 61 45
        55 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 45 45
        0 0 61 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4132 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2042_0555 :
    rowColumnCheck integerGrams directData pair2042 555 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair0555
    555 pair_query0555.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair0555
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair0555
      45 62 8 55 0
      0 0 0 0
      pair_query2042.permutations pair_query0555.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair0555
        2042 555 119 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query0555
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 55 62
        103 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 8 62
        16 1 38 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 55 45
        16 1 15 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 8 45
        103 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2042_1232 :
    rowColumnCheck integerGrams directData pair2042 1232 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair1232
    1232 pair_query1232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair1232
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair1232
      45 62 21 56 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2042.permutations pair_query1232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair1232
        2042 1232 119 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query1232
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 56 62
        101 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3036 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 21 62
        18 2 26 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 56 45
        18 2 15 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4175 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 21 45
        101 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4210 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2042_1317 :
    rowColumnCheck integerGrams directData pair2042 1317 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair1317
    1317 pair_query1317.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair1317
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair1317
      45 62 23 52 0
      0 0 0 0
      pair_query2042.permutations pair_query1317.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair1317
        2042 1317 119 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query1317
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 52 62
        1 1 18 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0745 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 23 62
        118 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query1603
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 23 52 45
        118 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4177 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 23 45
        1 1 35 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1408 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2042_1484 :
    rowColumnCheck integerGrams directData pair2042 1484 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair1484
    1484 pair_query1484.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair1484
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair1484
      45 62 27 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2042.permutations pair_query1484.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair1484
        2042 1484 119 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query1484
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 53 62
        5 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 27 62
        114 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query1871
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 27 53 45
        114 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4181 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 27 45
        5 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2042_1517 :
    rowColumnCheck integerGrams directData pair2042 1517 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair1517
    1517 pair_query1517.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair1517
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair1517
      45 62 28 47 0
      0 0 0 0
      pair_query2042.permutations pair_query1517.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair1517
        2042 1517 119 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query1517
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 47 62
        69 2 15 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 28 62
        50 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 47 45
        50 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 28 45
        69 2 25 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2042_1559 :
    rowColumnCheck integerGrams directData pair2042 1559 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair1559
    1559 pair_query1559.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair1559
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair1559
      45 62 29 51 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2042.permutations pair_query1559.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair1559
        2042 1559 119 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query1559
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 51 62
        65 2 15 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3044 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 29 62
        54 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3066 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 51 45
        54 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4183 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 29 45
        65 2 26 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2042_1769 :
    rowColumnCheck integerGrams directData pair2042 1769 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair1769
    1769 pair_query1769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair1769
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair1769
      45 62 35 54 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2042.permutations pair_query1769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair1769
        2042 1769 119 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query1769
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 54 62
        71 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3050 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 35 62
        48 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 54 45
        48 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 35 45
        71 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2042_1976 :
    rowColumnCheck integerGrams directData pair2042 1976 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair1976
    1976 pair_query1976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair1976
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair1976
      45 62 42 65 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2042.permutations pair_query1976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair1976
        2042 1976 119 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query1976
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 65 62
        102 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3057 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 42 62
        17 1 28 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 65 45
        17 1 35 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 42 45
        102 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2042_2042 :
    rowColumnCheck integerGrams directData pair2042 2042 = true := by
  apply row_decoded_column integerGrams directData pair2042 pair2042
    2042 pair_query2042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2042 pair2042
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2042 pair2042
      45 62 45 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2042.permutations pair_query2042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2042 pair2042
        2042 2042 119 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2042 pair_query2042
        holo_map119 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 62 62
        0 0 45 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 45 62
        119 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3077 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 62 45
        119 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 45 45
        0 0 62 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4199 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2043_0781 :
    rowColumnCheck integerGrams directData pair2043 781 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair0781
    781 pair_query0781.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair0781
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair0781
      45 63 12 55 0
      0 0 0 0
      pair_query2043.permutations pair_query0781.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair0781
        2043 781 115 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query0781
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 55 63
        99 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query3748
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 12 63
        16 1 38 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 55 45
        16 1 16 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 55 12 45
        99 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4276 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2043_1277 :
    rowColumnCheck integerGrams directData pair2043 1277 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair1277
    1277 pair_query1277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair1277
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair1277
      45 63 22 56 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2043.permutations pair_query1277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair1277
        2043 1277 115 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query1277
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 56 63
        97 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3037 ordered_query3815
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 22 63
        18 2 26 7 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0735 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 56 45
        18 2 16 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4243 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 56 22 45
        97 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4277 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2043_1318 :
    rowColumnCheck integerGrams directData pair2043 1318 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair1318
    1318 pair_query1318.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair1318
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair1318
      45 63 23 53 0
      0 0 0 0
      pair_query2043.permutations pair_query1318.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair1318
        2043 1318 115 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query1318
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 53 63
        1 1 18 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 23 63
        114 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query1604
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 23 53 45
        114 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4244 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 23 45
        1 1 36 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1448 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2043_1483 :
    rowColumnCheck integerGrams directData pair2043 1483 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair1483
    1483 pair_query1483.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair1483
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair1483
      45 63 27 52 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2043.permutations pair_query1483.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair1483
        2043 1483 115 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query1483
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 52 63
        5 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3042 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 27 63
        118 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3067 ordered_query1872
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 27 52 45
        118 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4248 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 27 45
        5 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2043_1521 :
    rowColumnCheck integerGrams directData pair2043 1521 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair1521
    1521 pair_query1521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair1521
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair1521
      45 63 28 51 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2043.permutations pair_query1521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair1521
        2043 1521 115 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query1521
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 51 63
        69 2 15 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 28 63
        54 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query1939
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 28 51 45
        54 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4249 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 28 45
        69 2 27 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2043_1555 :
    rowColumnCheck integerGrams directData pair2043 1555 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair1555
    1555 pair_query1555.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair1555
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair1555
      45 63 29 47 0
      0 0 0 0
      pair_query2043.permutations pair_query1555.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair1555
        2043 1555 115 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query1555
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 47 63
        65 2 15 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 29 63
        50 2 25 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 47 45
        50 2 16 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4250 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 29 45
        65 2 25 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2043_1800 :
    rowColumnCheck integerGrams directData pair2043 1800 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair1800
    1800 pair_query1800.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair1800
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair1800
      45 63 36 54 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2043.permutations pair_query1800.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair1800
        2043 1800 115 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query1800
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 54 63
        67 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3051 ordered_query3681
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 36 63
        48 2 26 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0735 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 54 45
        48 2 16 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 54 36 45
        67 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4275 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2043_2000 :
    rowColumnCheck integerGrams directData pair2043 2000 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair2000
    2000 pair_query2000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair2000
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair2000
      45 63 43 65 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2043.permutations pair_query2000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair2000
        2043 2000 115 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query2000
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 65 63
        98 2 14 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 43 63
        17 1 28 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 65 45
        17 1 36 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 43 45
        98 2 7 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4286 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0201 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2043_2043 :
    rowColumnCheck integerGrams directData pair2043 2043 = true := by
  apply row_decoded_column integerGrams directData pair2043 pair2043
    2043 pair_query2043.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2043 pair2043
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2043 pair2043
      45 63 45 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2043.permutations pair_query2043.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2043 pair2043
        2043 2043 115 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2043 pair_query2043
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 63 63
        0 0 45 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 45 63
        115 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3078 ordered_query3078
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 45 63 45
        115 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4266 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 45 45
        0 0 63 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4266 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2044_0056 :
    rowColumnCheck integerGrams directData pair2044 56 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair0056
    56 pair_query0056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair0056
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair0056
      45 64 0 56 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query2044.permutations pair_query0056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair0056
        2044 56 49 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query0056
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 56 64
        35 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 0 64
        18 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 56 45
        18 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4288 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 0 45
        35 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4344 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_2044_0991 :
    rowColumnCheck integerGrams directData pair2044 991 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair0991
    991 pair_query0991.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair0991
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair0991
      45 64 16 55 0
      0 0 0 0
      pair_query2044.permutations pair_query0991.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair0991
        2044 991 49 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query0991
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 55 64
        33 2 18 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 16 64
        16 1 38 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 55 45
        16 1 17 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 16 45
        33 2 27 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4343 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2044_1319 :
    rowColumnCheck integerGrams directData pair2044 1319 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1319
    1319 pair_query1319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1319
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1319
      45 64 23 54 0
      0 0 0 0
      pair_query2044.permutations pair_query1319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1319
        2044 1319 49 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1319
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 54 64
        1 1 18 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 23 64
        48 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 54 45
        48 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4311 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 23 45
        1 1 37 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1488 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2044_1592 :
    rowColumnCheck integerGrams directData pair2044 1592 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1592
    1592 pair_query1592.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1592
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1592
      45 64 30 47 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query2044.permutations pair_query1592.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1592
        2044 1592 49 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1592
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 47 64
        3 2 18 20 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3045 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 30 64
        50 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3062 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 47 45
        50 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4318 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 30 45
        3 2 25 9 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4335 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_2044_1629 :
    rowColumnCheck integerGrams directData pair2044 1629 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1629
    1629 pair_query1629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1629
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1629
      45 64 31 48 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2044.permutations pair_query1629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1629
        2044 1629 49 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1629
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 31 48 64
        11 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3046 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 31 64
        58 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3063 ordered_query2141
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 31 48 45
        58 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4319 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 31 45
        11 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4336 ordered_query2122
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2044_1665 :
    rowColumnCheck integerGrams directData pair2044 1665 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1665
    1665 pair_query1665.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1665
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1665
      45 64 32 49 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2044.permutations pair_query1665.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1665
        2044 1665 49 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1665
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 49 64
        139 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3047 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 32 64
        186 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3064 ordered_query2208
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 32 49 45
        186 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4320 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 32 45
        139 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4337 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2044_1700 :
    rowColumnCheck integerGrams directData pair2044 1700 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1700
    1700 pair_query1700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1700
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1700
      45 64 33 50 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2044.permutations pair_query1700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1700
        2044 1700 49 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1700
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 33 50 64
        131 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3048 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 33 64
        178 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3065 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 50 45
        178 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4321 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 33 45
        131 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4338 ordered_query2256
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2044_1734 :
    rowColumnCheck integerGrams directData pair2044 1734 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1734
    1734 pair_query1734.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1734
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1734
      45 64 34 51 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2044.permutations pair_query1734.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1734
        2044 1734 49 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1734
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 51 64
        7 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3049 ordered_query3481
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 34 64
        54 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3066 ordered_query2342
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 34 51 45
        54 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4322 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 51 34 45
        7 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4339 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2044_1767 :
    rowColumnCheck integerGrams directData pair2044 1767 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1767
    1767 pair_query1767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1767
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1767
      45 64 35 52 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2044.permutations pair_query1767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1767
        2044 1767 49 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1767
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 52 64
        71 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3050 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 35 64
        118 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3067 ordered_query2409
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 35 52 45
        118 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4323 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 35 45
        71 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4340 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2044_1799 :
    rowColumnCheck integerGrams directData pair2044 1799 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1799
    1799 pair_query1799.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1799
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1799
      45 64 36 53 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2044.permutations pair_query1799.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1799
        2044 1799 49 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1799
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 53 64
        67 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3051 ordered_query3615
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 36 64
        114 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3068 ordered_query2476
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 36 53 45
        114 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4324 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 53 36 45
        67 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4341 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2044_1842 :
    rowColumnCheck integerGrams directData pair2044 1842 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair1842
    1842 pair_query1842.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair1842
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair1842
      45 64 37 66 0
      0 0 0 0
      pair_query2044.permutations pair_query1842.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair1842
        2044 1842 49 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query1842
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 66 64
        34 1 17 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 37 64
        19 2 22 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 66 45
        19 2 25 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 37 45
        34 1 29 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1167 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2044_2023 :
    rowColumnCheck integerGrams directData pair2044 2023 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair2023
    2023 pair_query2023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair2023
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair2023
      45 64 44 65 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2044.permutations pair_query2023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair2023
        2044 2023 49 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query2023
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 65 64
        32 1 27 29 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3059 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 44 64
        17 1 28 27 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 65 45
        17 1 37 38 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4332 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 44 45
        32 1 39 37 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4353 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1597 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2044_2044 :
    rowColumnCheck integerGrams directData pair2044 2044 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair2044
    2044 pair_query2044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair2044
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair2044
      45 64 45 64 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2044.permutations pair_query2044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair2044
        2044 2044 49 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query2044
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 64 64
        0 0 45 64 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 45 64
        49 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 64 45
        49 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4333 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 45 45
        0 0 64 45 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4333 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2044_2058 :
    rowColumnCheck integerGrams directData pair2044 2058 = true := by
  apply row_decoded_column integerGrams directData pair2044 pair2058
    2058 pair_query2058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2044 pair2058
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2044 pair2058
      45 64 46 57 0
      0 0 0 0
      pair_query2044.permutations pair_query2058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2044 pair2058
        2044 2058 49 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2044 pair_query2058
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 57 64
        2 1 27 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 46 64
        51 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 57 45
        51 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4334 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 46 45
        2 1 19 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4345 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0797 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_0047 :
    rowColumnCheck integerGrams directData pair2045 47 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair0047
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair0047
      45 65 0 47 0
      0 0 0 0
      pair_query2045.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair0047
        2045 47 17 1 18 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 47 65
        35 2 17 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3015 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 0 65
        50 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 47 45
        50 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4355 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 0 45
        35 2 25 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_0114 :
    rowColumnCheck integerGrams directData pair2045 114 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair0114
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair0114
      45 65 1 48 0
      0 0 0 0
      pair_query2045.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair0114
        2045 114 17 1 18 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 48 65
        43 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3016 ordered_query3281
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 1 65
        58 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query0132
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 1 48 45
        58 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4356 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 48 1 45
        43 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4403 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_0180 :
    rowColumnCheck integerGrams directData pair2045 180 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair0180
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair0180
      45 65 2 49 0
      0 0 0 0
      pair_query2045.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair0180
        2045 180 17 1 18 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 49 65
        171 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3017 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 2 65
        186 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 49 45
        186 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4357 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 2 45
        171 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2045_0245 :
    rowColumnCheck integerGrams directData pair2045 245 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair0245
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair0245
      45 65 3 50 0
      0 0 0 0
      pair_query2045.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair0245
        2045 245 17 1 18 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 50 65
        163 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3018 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 3 65
        178 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 50 45
        178 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 3 45
        163 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_0309 :
    rowColumnCheck integerGrams directData pair2045 309 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair0309
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair0309
      45 65 4 51 0
      0 0 0 0
      pair_query2045.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair0309
        2045 309 17 1 18 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 51 65
        39 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query3482
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 4 65
        54 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 51 45
        54 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 51 4 45
        39 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4406 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_0552 :
    rowColumnCheck integerGrams directData pair2045 552 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair0552
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair0552
      45 65 8 52 0
      0 0 0 0
      pair_query2045.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair0552
        2045 552 17 1 18 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 52 65
        103 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query3549
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 8 65
        118 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 52 45
        118 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4363 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 52 8 45
        103 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4407 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_0779 :
    rowColumnCheck integerGrams directData pair2045 779 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair0779
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair0779
      45 65 12 53 0
      0 0 0 0
      pair_query2045.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair0779
        2045 779 17 1 18 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 53 65
        99 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3027 ordered_query3616
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 12 65
        114 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 53 45
        114 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 53 12 45
        99 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4408 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_0990 :
    rowColumnCheck integerGrams directData pair2045 990 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair0990
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair0990
      45 65 16 54 0
      0 0 0 0
      pair_query2045.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair0990
        2045 990 17 1 18 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 54 65
        33 2 18 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 16 65
        48 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3069 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 54 45
        48 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4371 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 16 45
        33 2 26 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4409 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_1320 :
    rowColumnCheck integerGrams directData pair2045 1320 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1320
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1320
      45 65 23 55 0
      0 0 0 0
      pair_query2045.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1320
        2045 1320 17 1 18 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 55 65
        1 1 18 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 23 65
        16 1 38 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 55 45
        16 1 18 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 23 45
        1 1 38 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1528 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_1601 :
    rowColumnCheck integerGrams directData pair2045 1601 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1601
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1601
      45 65 30 56 0
      0 0 0 0
      pair_query2045.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1601
        2045 1601 17 1 18 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 56 65
        3 2 18 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 30 65
        18 2 26 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 56 45
        18 2 18 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4385 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 30 45
        3 2 26 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2045_1833 :
    rowColumnCheck integerGrams directData pair2045 1833 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1833
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1833
      45 65 37 57 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2045.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1833
        2045 1833 17 1 18 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 57 65
        34 1 17 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3052 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 37 65
        51 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3072 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 57 45
        51 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4392 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 37 45
        34 1 19 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0767 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2045_1863 :
    rowColumnCheck integerGrams directData pair2045 1863 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1863
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1863
      45 65 38 58 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2045.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1863
        2045 1863 17 1 18 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 38 58 65
        42 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3053 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 58 38 65
        59 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3073 ordered_query2611
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 38 58 45
        59 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4393 ordered_query3931
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 38 45
        42 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4413 ordered_query2591
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2045_1892 :
    rowColumnCheck integerGrams directData pair2045 1892 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1892
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1892
      45 65 39 59 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2045.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1892
        2045 1892 17 1 18 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 59 65
        170 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3054 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 39 65
        187 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3074 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 59 45
        187 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4394 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 39 45
        170 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4414 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2045_1920 :
    rowColumnCheck integerGrams directData pair2045 1920 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1920
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1920
      45 65 40 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2045.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1920
        2045 1920 17 1 18 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 60 65
        162 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3055 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 60 40 65
        179 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3075 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 60 45
        179 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4395 ordered_query4065
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 40 45
        162 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4415 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2045_1947 :
    rowColumnCheck integerGrams directData pair2045 1947 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1947
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1947
      45 65 41 61 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2045.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1947
        2045 1947 17 1 18 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 61 65
        38 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3056 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 41 65
        55 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3076 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 61 45
        55 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4396 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 41 45
        38 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4416 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2045_1973 :
    rowColumnCheck integerGrams directData pair2045 1973 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1973
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1973
      45 65 42 62 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2045.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1973
        2045 1973 17 1 18 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 62 65
        102 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3057 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 62 42 65
        119 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3077 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 62 45
        119 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4397 ordered_query4199
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 42 45
        102 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4417 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2045_1998 :
    rowColumnCheck integerGrams directData pair2045 1998 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair1998
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair1998
      45 65 43 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2045.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair1998
        2045 1998 17 1 18 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 63 65
        98 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3058 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 63 43 65
        115 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3078 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 63 45
        115 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4398 ordered_query4266
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 43 45
        98 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4418 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2045_2022 :
    rowColumnCheck integerGrams directData pair2045 2022 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair2022
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair2022
      45 65 44 64 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2045.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair2022
        2045 2022 17 1 18 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 64 65
        32 1 27 39 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 44 65
        49 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3079 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 64 45
        49 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4399 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 44 45
        32 1 29 37 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1197 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2045_2045 :
    rowColumnCheck integerGrams directData pair2045 2045 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair2045
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair2045
      45 65 45 65 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2045.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair2045
        2045 2045 17 1 18 18 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 65 65
        0 0 45 65 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 45 65
        17 1 28 28 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 65 45
        17 1 38 38 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 45 45
        0 0 65 45 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4400 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2045_2067 :
    rowColumnCheck integerGrams directData pair2045 2067 = true := by
  apply row_decoded_column integerGrams directData pair2045 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2045 pair2067
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2045 pair2067
      45 65 46 66 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2045.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2045 pair2067
        2045 2067 17 1 18 19 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2045 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 66 65
        2 1 27 39 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 46 65
        19 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 66 45
        19 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4401 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 46 45
        2 1 29 37 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1197 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2046_0054 :
    rowColumnCheck integerGrams directData pair2046 54 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair0054
    54 pair_query0054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair0054
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair0054
      45 66 0 54 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query2046.permutations pair_query0054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair0054
        2046 54 19 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query0054
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 54 66
        35 2 17 22 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3015 ordered_query3684
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 54 0 66
        48 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3069 ordered_query0066
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 0 54 45
        48 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query4422 ordered_query3663
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 54 0 45
        35 2 27 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query4476 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_2046_0983 :
    rowColumnCheck integerGrams directData pair2046 983 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair0983
    983 pair_query0983.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair0983
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair0983
      45 66 16 47 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query2046.permutations pair_query0983.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair0983
        2046 983 19 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query0983
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 47 66
        33 2 18 20 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query3215
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 47 16 66
        50 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3062 ordered_query1138
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 16 47 45
        50 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query4438 ordered_query3194
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 47 16 45
        33 2 25 9 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query4469 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_2046_1034 :
    rowColumnCheck integerGrams directData pair2046 1034 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1034
    1034 pair_query1034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1034
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1034
      45 66 17 48 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2046.permutations pair_query1034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1034
        2046 1034 19 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1034
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 48 66
        41 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3032 ordered_query3282
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 48 17 66
        58 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3063 ordered_query1205
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 17 48 45
        58 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4439 ordered_query3261
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 48 17 45
        41 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4470 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2046_1084 :
    rowColumnCheck integerGrams directData pair2046 1084 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1084
    1084 pair_query1084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1084
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1084
      45 66 18 49 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2046.permutations pair_query1084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1084
        2046 1084 19 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1084
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 18 49 66
        169 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3033 ordered_query3349
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 18 66
        186 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query1272
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 18 49 45
        186 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4440 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 49 18 45
        169 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4471 ordered_query1251
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2046_1133 :
    rowColumnCheck integerGrams directData pair2046 1133 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1133
    1133 pair_query1133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1133
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1133
      45 66 19 50 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2046.permutations pair_query1133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1133
        2046 1133 19 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1133
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 19 50 66
        161 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3034 ordered_query3416
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 50 19 66
        178 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3065 ordered_query1339
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 19 50 45
        178 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4441 ordered_query3395
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 50 19 45
        161 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4472 ordered_query1318
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2046_1181 :
    rowColumnCheck integerGrams directData pair2046 1181 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1181
    1181 pair_query1181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1181
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1181
      45 66 20 51 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2046.permutations pair_query1181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1181
        2046 1181 19 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1181
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 51 66
        37 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query3483
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 20 66
        54 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query1406
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 20 51 45
        54 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4442 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 51 20 45
        37 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4473 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2046_1228 :
    rowColumnCheck integerGrams directData pair2046 1228 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1228
    1228 pair_query1228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1228
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1228
      45 66 21 52 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2046.permutations pair_query1228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1228
        2046 1228 19 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1228
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 52 66
        101 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3036 ordered_query3550
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 52 21 66
        118 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3067 ordered_query1473
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 21 52 45
        118 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4443 ordered_query3529
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 52 21 45
        101 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4474 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2046_1274 :
    rowColumnCheck integerGrams directData pair2046 1274 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1274
    1274 pair_query1274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1274
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1274
      45 66 22 53 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2046.permutations pair_query1274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1274
        2046 1274 19 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1274
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 53 66
        97 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3037 ordered_query3617
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 53 22 66
        114 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3068 ordered_query1540
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 22 53 45
        114 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4444 ordered_query3596
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 53 22 45
        97 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4475 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2046_1321 :
    rowColumnCheck integerGrams directData pair2046 1321 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1321
    1321 pair_query1321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1321
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1321
      45 66 23 56 0
      0 0 0 0
      pair_query2046.permutations pair_query1321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1321
        2046 1321 19 2 12 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1321
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 56 66
        1 1 18 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3038 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 23 66
        18 2 26 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3071 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 56 45
        18 2 19 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 23 45
        1 1 39 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1568 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2046_1600 :
    rowColumnCheck integerGrams directData pair2046 1600 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1600
    1600 pair_query1600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1600
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1600
      45 66 30 55 0
      0 0 0 0
      pair_query2046.permutations pair_query1600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1600
        2046 1600 19 2 12 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1600
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 55 66
        3 2 18 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 30 66
        16 1 38 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 55 45
        16 1 19 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0788 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 30 45
        3 2 27 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4477 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2046_1840 :
    rowColumnCheck integerGrams directData pair2046 1840 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair1840
    1840 pair_query1840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair1840
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair1840
      45 66 37 64 0
      0 0 0 0
      pair_query2046.permutations pair_query1840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair1840
        2046 1840 19 2 12 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query1840
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 64 66
        34 1 17 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 37 66
        49 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 64 45
        49 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4459 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 37 45
        34 1 39 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1567 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2046_2015 :
    rowColumnCheck integerGrams directData pair2046 2015 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair2015
    2015 pair_query2015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair2015
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair2015
      45 66 44 57 0
      0 0 0 0
      pair_query2046.permutations pair_query2015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair2015
        2046 2015 19 2 12 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query2015
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 57 66
        32 1 27 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 57 44 66
        51 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3072 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 57 45
        51 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4466 ordered_query3864
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 44 45
        32 1 19 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4479 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0797 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2046_2046 :
    rowColumnCheck integerGrams directData pair2046 2046 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair2046
    2046 pair_query2046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair2046
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair2046
      45 66 45 66 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2046.permutations pair_query2046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair2046
        2046 2046 19 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query2046
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 66 66
        0 0 45 66 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 45 66
        19 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 66 45
        19 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4467 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 45 45
        0 0 66 45 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4467 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2046_2066 :
    rowColumnCheck integerGrams directData pair2046 2066 = true := by
  apply row_decoded_column integerGrams directData pair2046 pair2066
    2066 pair_query2066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2046 pair2066
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2046 pair2066
      45 66 46 65 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2046.permutations pair_query2066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2046 pair2066
        2046 2066 19 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2046 pair_query2066
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 65 66
        2 1 27 29 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3061 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 46 66
        17 1 28 29 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 65 45
        17 1 39 38 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4468 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 46 45
        2 1 39 37 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4487 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1597 (by decide +kernel))
  · exact scalar056_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
