/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/Columns03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0387_1782 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/Columns03.coefficient_0387_1782
   digest: Exact coefficient_0387_1782 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0387_1782 :
    rowColumnCheck integerGrams directData pair0387 1782 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1782
      6 6 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1782
        387 1782 0 0 6 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 36 6
        236 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1813 :
    rowColumnCheck integerGrams directData pair0387 1813 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1813
      6 6 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1813
        387 1813 0 0 6 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 37 6
        141 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0439 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0387_1843 :
    rowColumnCheck integerGrams directData pair0387 1843 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1843
      6 6 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1843
        387 1843 0 0 6 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 38 6
        133 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1872 :
    rowColumnCheck integerGrams directData pair0387 1872 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1872
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1872
      6 6 39 39 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1872
        387 1872 0 0 6 39 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 39 6
        5 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1900 :
    rowColumnCheck integerGrams directData pair0387 1900 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1900
      6 6 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1900
        387 1900 0 0 6 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 40 6
        13 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1927 :
    rowColumnCheck integerGrams directData pair0387 1927 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1927
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1927
      6 6 41 41 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1927
        387 1927 0 0 6 41 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 41 6
        137 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1953 :
    rowColumnCheck integerGrams directData pair0387 1953 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1953
      6 6 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1953
        387 1953 0 0 6 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 42 6
        201 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1978 :
    rowColumnCheck integerGrams directData pair0387 1978 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1978
      6 6 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1978
        387 1978 0 0 6 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 43 6
        205 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2002 :
    rowColumnCheck integerGrams directData pair0387 2002 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2002
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2002
      6 6 44 44 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2002
        387 2002 0 0 6 44 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 44 44 6
        143 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0446 ordered_query2954
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2025 :
    rowColumnCheck integerGrams directData pair0387 2025 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2025
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2025
      6 6 45 45 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2025
        387 2025 0 0 6 45 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 45 45 6
        175 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0447 ordered_query3021
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2047 :
    rowColumnCheck integerGrams directData pair0387 2047 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2047
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2047
      6 6 46 46 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2047
        387 2047 0 0 6 46 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 46 46 6
        173 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0448 ordered_query3088
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2068 :
    rowColumnCheck integerGrams directData pair0387 2068 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2068
      6 6 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2068
        387 2068 0 0 6 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 47 6
        157 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0449 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
