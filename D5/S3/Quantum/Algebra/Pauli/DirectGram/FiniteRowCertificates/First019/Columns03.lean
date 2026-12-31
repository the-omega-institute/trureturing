/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/Columns03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1102_1782 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First019/Columns03.coefficient_1102_1782
   digest: Exact coefficient_1102_1782 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Entries019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1102_1782 :
    rowColumnCheck integerGrams directData pair1102 1782 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1782
      19 19 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1782
        1102 1782 0 0 19 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 36 36 19
        226 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1309 ordered_query2431
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1813 :
    rowColumnCheck integerGrams directData pair1102 1813 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1813
      19 19 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1102.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1813
        1102 1813 0 0 19 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 37 37 19
        131 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1310 ordered_query2498
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1102_1843 :
    rowColumnCheck integerGrams directData pair1102 1843 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1843
      19 19 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1843
        1102 1843 0 0 19 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 38 38 19
        139 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1311 ordered_query2565
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1872 :
    rowColumnCheck integerGrams directData pair1102 1872 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1872
      19 19 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1872
        1102 1872 0 0 19 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 39 39 19
        11 3 4 9 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1312 ordered_query2632
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_1900 :
    rowColumnCheck integerGrams directData pair1102 1900 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1900
      19 19 40 40 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1900
        1102 1900 0 0 19 40 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 40 40 19
        3 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1313 ordered_query2699
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_1927 :
    rowColumnCheck integerGrams directData pair1102 1927 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1927
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1927
      19 19 41 41 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1102.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1927
        1102 1927 0 0 19 41 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 41 41 19
        135 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1314 ordered_query2766
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1102_1953 :
    rowColumnCheck integerGrams directData pair1102 1953 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1953
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1953
      19 19 42 42 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1102.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1953
        1102 1953 0 0 19 42 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 42 42 19
        199 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1315 ordered_query2833
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1102_1978 :
    rowColumnCheck integerGrams directData pair1102 1978 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair1978
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair1978
      19 19 43 43 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1102.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair1978
        1102 1978 0 0 19 43 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 43 43 19
        195 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1316 ordered_query2900
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1102_2002 :
    rowColumnCheck integerGrams directData pair1102 2002 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair2002
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair2002
      19 19 44 44 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1102.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair2002
        1102 2002 0 0 19 44 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 44 44 19
        129 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1317 ordered_query2967
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1102_2025 :
    rowColumnCheck integerGrams directData pair1102 2025 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair2025
      19 19 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair2025
        1102 2025 0 0 19 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 45 45 19
        161 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1318 ordered_query3034
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_2047 :
    rowColumnCheck integerGrams directData pair1102 2047 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair2047
      19 19 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query1102.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair2047
        1102 2047 0 0 19 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 46 46 19
        163 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1319 ordered_query3101
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1102_2068 :
    rowColumnCheck integerGrams directData pair1102 2068 = true := by
  apply row_decoded_column integerGrams directData pair1102 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1102 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1102 pair2068
      19 19 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1102.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1102 pair2068
        1102 2068 0 0 19 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1102 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 47 47 19
        147 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1320 ordered_query3168
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
