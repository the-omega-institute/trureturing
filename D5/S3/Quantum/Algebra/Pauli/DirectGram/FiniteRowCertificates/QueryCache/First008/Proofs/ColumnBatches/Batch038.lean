/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch038
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch038.coefficient_0562_1853
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0562_1853 :
    rowColumnCheck integerGrams directData pair0562 1853 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1853
      8 62 38 48 0
      0 0 0 0
      pair_query0562.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1853
        562 1853 16 1 5 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 48 62
        77 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 38 62
        93 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query2608
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 38 48 8
        93 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4192 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 38 8
        77 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4202 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1882 :
    rowColumnCheck integerGrams directData pair0562 1882 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1882
      8 62 39 49 0
      0 0 0 0
      pair_query0562.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1882
        562 1882 16 1 5 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 49 62
        205 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 39 62
        221 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 49 8
        221 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 39 8
        205 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1910 :
    rowColumnCheck integerGrams directData pair0562 1910 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1910
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1910
      8 62 40 50 0
      0 0 0 0
      pair_query0562.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1910
        562 1910 16 1 5 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 50 62
        197 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 40 62
        213 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query2742
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 40 50 8
        213 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4194 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 40 8
        197 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1937 :
    rowColumnCheck integerGrams directData pair0562 1937 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1937
      8 62 41 51 0
      0 0 0 0
      pair_query0562.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1937
        562 1937 16 1 5 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 51 62
        65 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 41 62
        81 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 51 8
        81 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 41 8
        65 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4205 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1963 :
    rowColumnCheck integerGrams directData pair0562 1963 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1963
      8 62 42 52 0
      0 0 0 0
      pair_query0562.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1963
        562 1963 16 1 5 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 52 62
        1 1 5 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 42 62
        17 1 5 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 52 8
        17 1 35 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 42 8
        1 1 35 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1415 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_1988 :
    rowColumnCheck integerGrams directData pair0562 1988 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair1988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair1988
      8 62 43 53 0
      0 0 0 0
      pair_query0562.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair1988
        562 1988 16 1 5 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 53 62
        5 2 8 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 43 62
        21 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 53 8
        21 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4197 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 43 8
        5 2 26 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_2012 :
    rowColumnCheck integerGrams directData pair0562 2012 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair2012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair2012
      8 62 44 54 0
      0 0 0 0
      pair_query0562.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair2012
        562 2012 16 1 5 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 54 62
        71 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 44 62
        87 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 54 8
        87 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4198 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 44 8
        71 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_2035 :
    rowColumnCheck integerGrams directData pair0562 2035 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair2035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair2035
      8 62 45 55 0
      0 0 0 0
      pair_query0562.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair2035
        562 2035 16 1 5 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 55 62
        103 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 45 62
        119 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0591 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 55 8
        119 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 45 8
        103 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0562_2057 :
    rowColumnCheck integerGrams directData pair0562 2057 = true := by
  apply row_decoded_column integerGrams directData pair0562 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0562 pair2057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0562 pair2057
      8 62 46 56 0
      0 0 0 0
      pair_query0562.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0562 pair2057
        562 2057 16 1 5 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0562 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 56 62
        101 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0582 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 46 62
        117 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0592 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 56 8
        117 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4200 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 46 8
        101 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0061 :
    rowColumnCheck integerGrams directData pair0563 61 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0061
    61 pair_query0061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0061
      8 63 0 61 0
      0 0 0 0
      pair_query0563.permutations pair_query0061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0061
        563 61 20 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0061
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 61 63
        68 1 10 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 0 63
        80 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 61 8
        80 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4221 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 0 8
        68 1 39 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0315 :
    rowColumnCheck integerGrams directData pair0563 315 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0315
    315 pair_query0315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0315
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0315
      8 63 4 57 0
      0 0 0 0
      pair_query0563.permutations pair_query0315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0315
        563 315 20 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0315
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 57 63
        64 1 20 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 4 63
        84 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 57 8
        84 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4225 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 4 8
        64 1 19 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0378 :
    rowColumnCheck integerGrams directData pair0563 378 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0378
    378 pair_query0378.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0378
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0378
      8 63 5 58 0
      0 0 0 0
      pair_query0563.permutations pair_query0378.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0378
        563 378 20 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0378
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 58 63
        72 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query3949
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 5 63
        92 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query0398
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 5 58 8
        92 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4226 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 58 5 8
        72 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4279 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0440 :
    rowColumnCheck integerGrams directData pair0563 440 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0440
    440 pair_query0440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0440
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0440
      8 63 6 59 0
      0 0 0 0
      pair_query0563.permutations pair_query0440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0440
        563 440 20 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0440
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 59 63
        200 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 6 63
        220 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 59 8
        220 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 6 8
        200 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4280 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0501 :
    rowColumnCheck integerGrams directData pair0563 501 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0501
    501 pair_query0501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0501
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0501
      8 63 7 60 0
      0 0 0 0
      pair_query0563.permutations pair_query0501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0501
        563 501 20 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0501
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 60 63
        192 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 7 63
        212 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 60 8
        212 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4228 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 7 8
        192 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_0563 :
    rowColumnCheck integerGrams directData pair0563 563 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0563
    563 pair_query0563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0563
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0563
      8 63 8 63 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0563.permutations pair_query0563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0563
        563 563 20 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0563
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 63 63
        0 0 8 63 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 8 63
        20 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 63 8
        20 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 8 8
        0 0 63 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4229 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0563_0788 :
    rowColumnCheck integerGrams directData pair0563 788 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair0788
    788 pair_query0788.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair0788
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair0788
      8 63 12 62 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0563.permutations pair_query0788.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair0788
        563 788 20 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query0788
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 62 63
        4 1 20 29 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 12 63
        16 1 5 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 62 8
        16 1 16 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 12 8
        4 1 39 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4283 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0563_1194 :
    rowColumnCheck integerGrams directData pair0563 1194 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1194
    1194 pair_query1194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1194
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1194
      8 63 20 64 0
      0 0 0 0
      pair_query0563.permutations pair_query1194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1194
        563 1194 20 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1194
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 64 63
        66 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 20 63
        86 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query1403
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 20 64 8
        86 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4241 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 20 8
        66 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_1496 :
    rowColumnCheck integerGrams directData pair0563 1496 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1496
    1496 pair_query1496.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1496
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1496
      8 63 27 65 0
      0 0 0 0
      pair_query0563.permutations pair_query1496.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1496
        563 1496 20 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1496
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 65 63
        98 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 27 63
        118 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query1872
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 27 65 8
        118 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4248 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 27 8
        98 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4286 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0563_1749 :
    rowColumnCheck integerGrams directData pair0563 1749 = true := by
  apply row_decoded_column integerGrams directData pair0563 pair1749
    1749 pair_query1749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0563 pair1749
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0563 pair1749
      8 63 34 66 0
      0 0 0 0
      pair_query0563.permutations pair_query1749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0563 pair1749
        563 1749 20 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0563 pair_query1749
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 66 63
        96 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query4485
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 34 63
        116 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query2341
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 34 66 8
        116 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4255 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 66 34 8
        96 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4287 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
