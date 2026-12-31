/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/Columns03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1053_1782 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First018/Columns03.coefficient_1053_1782
   digest: Exact coefficient_1053_1782 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Entries018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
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

theorem coefficient_1053_1782 :
    rowColumnCheck integerGrams directData pair1053 1782 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1782
      18 18 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1782
        1053 1782 0 0 18 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 36 36 18
        234 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1242 ordered_query2430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_1813 :
    rowColumnCheck integerGrams directData pair1053 1813 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1813
      18 18 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1053.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1813
        1053 1813 0 0 18 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 37 37 18
        139 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1243 ordered_query2497
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1053_1843 :
    rowColumnCheck integerGrams directData pair1053 1843 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1843
      18 18 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1843
        1053 1843 0 0 18 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 38 38 18
        131 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1244 ordered_query2564
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_1872 :
    rowColumnCheck integerGrams directData pair1053 1872 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1872
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1872
      18 18 39 39 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1053.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1872
        1053 1872 0 0 18 39 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 39 39 18
        3 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1245 ordered_query2631
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1053_1900 :
    rowColumnCheck integerGrams directData pair1053 1900 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1900
      18 18 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1900
        1053 1900 0 0 18 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 40 40 18
        11 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1246 ordered_query2698
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_1927 :
    rowColumnCheck integerGrams directData pair1053 1927 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1927
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1927
      18 18 41 41 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1053.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1927
        1053 1927 0 0 18 41 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 41 41 18
        143 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1247 ordered_query2765
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1053_1953 :
    rowColumnCheck integerGrams directData pair1053 1953 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1953
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1953
      18 18 42 42 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1053.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1953
        1053 1953 0 0 18 42 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 42 42 18
        207 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1248 ordered_query2832
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1053_1978 :
    rowColumnCheck integerGrams directData pair1053 1978 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair1978
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair1978
      18 18 43 43 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1053.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair1978
        1053 1978 0 0 18 43 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 43 43 18
        203 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1249 ordered_query2899
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1053_2002 :
    rowColumnCheck integerGrams directData pair1053 2002 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair2002
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair2002
      18 18 44 44 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1053.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair2002
        1053 2002 0 0 18 44 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 44 18
        137 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1250 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1053_2025 :
    rowColumnCheck integerGrams directData pair1053 2025 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair2025
      18 18 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair2025
        1053 2025 0 0 18 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 45 45 18
        169 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1251 ordered_query3033
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_2047 :
    rowColumnCheck integerGrams directData pair1053 2047 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair2047
      18 18 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query1053.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair2047
        1053 2047 0 0 18 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 46 46 18
        171 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1252 ordered_query3100
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1053_2068 :
    rowColumnCheck integerGrams directData pair1053 2068 = true := by
  apply row_decoded_column integerGrams directData pair1053 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1053 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1053 pair2068
      18 18 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1053.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1053 pair2068
        1053 2068 0 0 18 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1053 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 47 47 18
        155 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1253 ordered_query3167
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
