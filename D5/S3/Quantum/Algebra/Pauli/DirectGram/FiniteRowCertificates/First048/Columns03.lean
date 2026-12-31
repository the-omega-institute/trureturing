/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/Columns03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2088_1782 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048/Columns03.coefficient_2088_1782
   digest: Exact coefficient_2088_1782 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2088_1782 :
    rowColumnCheck integerGrams directData pair2088 1782 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1782
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1782
      48 48 36 36 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2088.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1782
        2088 1782 0 0 48 36 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 36 36 48
        121 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3252 ordered_query2460
        mixed_map121 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2088_1813 :
    rowColumnCheck integerGrams directData pair2088 1813 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1813
      48 48 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2088.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1813
        2088 1813 0 0 48 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 37 48
        24 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2088_1843 :
    rowColumnCheck integerGrams directData pair2088 1843 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1843
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1843
      48 48 38 38 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2088.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1843
        2088 1843 0 0 48 38 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 38 48
        16 1 21 31 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3254 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0871 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2088_1872 :
    rowColumnCheck integerGrams directData pair2088 1872 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1872
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1872
      48 48 39 39 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2088.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1872
        2088 1872 0 0 48 39 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 39 48
        144 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3255 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2088_1900 :
    rowColumnCheck integerGrams directData pair2088 1900 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1900
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1900
      48 48 40 40 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2088.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1900
        2088 1900 0 0 48 40 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 40 40 48
        152 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3256 ordered_query2728
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2088_1927 :
    rowColumnCheck integerGrams directData pair2088 1927 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1927
      48 48 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1927
        2088 1927 0 0 48 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 41 41 48
        28 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3257 ordered_query2795
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_1953 :
    rowColumnCheck integerGrams directData pair2088 1953 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1953
      48 48 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1953
        2088 1953 0 0 48 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 42 42 48
        92 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3258 ordered_query2862
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_1978 :
    rowColumnCheck integerGrams directData pair2088 1978 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair1978
      48 48 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair1978
        2088 1978 0 0 48 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 43 43 48
        88 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3259 ordered_query2929
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_2002 :
    rowColumnCheck integerGrams directData pair2088 2002 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair2002
      48 48 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair2002
        2088 2002 0 0 48 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 44 44 48
        26 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3260 ordered_query2996
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_2025 :
    rowColumnCheck integerGrams directData pair2088 2025 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair2025
      48 48 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair2025
        2088 2025 0 0 48 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 45 45 48
        58 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3261 ordered_query3063
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_2047 :
    rowColumnCheck integerGrams directData pair2088 2047 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair2047
      48 48 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2088.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair2047
        2088 2047 0 0 48 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 46 46 48
        56 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3262 ordered_query3130
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2088_2068 :
    rowColumnCheck integerGrams directData pair2088 2068 = true := by
  apply row_decoded_column integerGrams directData pair2088 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2088 pair2068
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2088 pair2068
      48 48 47 47 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2088.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2088 pair2068
        2088 2068 0 0 48 47 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2088 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 47 48
        8 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3263 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
