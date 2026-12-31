/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/Columns03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_0793_1782 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/Columns03.coefficient_0793_1782
   digest: Exact coefficient_0793_1782 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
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

theorem coefficient_0793_1782 :
    rowColumnCheck integerGrams directData pair0793 1782 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1782
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1782
      13 13 36 36 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0793.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1782
        793 1782 0 0 13 36 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0907 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 36 36 13
        40 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0907 ordered_query2425
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0793_1813 :
    rowColumnCheck integerGrams directData pair0793 1813 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1813
      13 13 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0793.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1813
        793 1813 0 0 13 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 37 37 13
        73 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0908 ordered_query2492
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0793_1843 :
    rowColumnCheck integerGrams directData pair0793 1843 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1843
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1843
      13 13 38 38 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0793.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1843
        793 1843 0 0 13 38 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0909 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 38 38 13
        65 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0909 ordered_query2559
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0793_1872 :
    rowColumnCheck integerGrams directData pair0793 1872 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1872
      13 13 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query0793.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1872
        793 1872 0 0 13 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0910 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 39 39 13
        193 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0910 ordered_query2626
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0793_1900 :
    rowColumnCheck integerGrams directData pair0793 1900 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1900
      13 13 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query0793.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1900
        793 1900 0 0 13 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0911 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 40 40 13
        201 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0911 ordered_query2693
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0793_1927 :
    rowColumnCheck integerGrams directData pair0793 1927 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1927
      13 13 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query0793.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1927
        793 1927 0 0 13 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0912 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 41 41 13
        77 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0912 ordered_query2760
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0793_1953 :
    rowColumnCheck integerGrams directData pair0793 1953 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1953
      13 13 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query0793.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1953
        793 1953 0 0 13 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 42 42 13
        13 3 6 12 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0913 ordered_query2827
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0793_1978 :
    rowColumnCheck integerGrams directData pair0793 1978 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair1978
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair1978
      13 13 43 43 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0793.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair1978
        793 1978 0 0 13 43 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 43 43 13
        9 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0914 ordered_query2894
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0793_2002 :
    rowColumnCheck integerGrams directData pair0793 2002 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair2002
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair2002
      13 13 44 44 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0793.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair2002
        793 2002 0 0 13 44 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0915 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 44 44 13
        75 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0915 ordered_query2961
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0793_2025 :
    rowColumnCheck integerGrams directData pair0793 2025 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair2025
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair2025
      13 13 45 45 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0793.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair2025
        793 2025 0 0 13 45 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 45 45 13
        107 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0916 ordered_query3028
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0793_2047 :
    rowColumnCheck integerGrams directData pair0793 2047 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair2047
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair2047
      13 13 46 46 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0793.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair2047
        793 2047 0 0 13 46 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 46 46 13
        105 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0917 ordered_query3095
        mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0793_2068 :
    rowColumnCheck integerGrams directData pair0793 2068 = true := by
  apply row_decoded_column integerGrams directData pair0793 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0793 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0793 pair2068
      13 13 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0793.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0793 pair2068
        793 2068 0 0 13 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0793 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0918 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 47 47 13
        89 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0918 ordered_query3162
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
