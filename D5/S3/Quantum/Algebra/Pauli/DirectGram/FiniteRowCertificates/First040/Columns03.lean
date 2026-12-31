/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/Columns03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1900_1782 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/Columns03.coefficient_1900_1782
   digest: Exact coefficient_1900_1782 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Entries040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1900_1782 :
    rowColumnCheck integerGrams directData pair1900 1782 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1782
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1782
      40 40 36 36 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1900.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1782
        1900 1782 0 0 40 36 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 36 36 40
        225 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2716 ordered_query2452
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1900_1813 :
    rowColumnCheck integerGrams directData pair1900 1813 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1813
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1813
      40 40 37 37 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1900.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1813
        1900 1813 0 0 40 37 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2717 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 37 40
        128 1 17 7 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2717 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0687 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1900_1843 :
    rowColumnCheck integerGrams directData pair1900 1843 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1843
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1843
      40 40 38 38 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1900.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1843
        1900 1843 0 0 40 38 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 38 40
        136 1 37 27 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2718 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1507 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1900_1872 :
    rowColumnCheck integerGrams directData pair1900 1872 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1872
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1872
      40 40 39 39 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1900.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1872
        1900 1872 0 0 40 39 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 39 40
        8 1 37 27 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2719 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1507 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1900_1900 :
    rowColumnCheck integerGrams directData pair1900 1900 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1900
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1900
      40 40 40 40 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1900.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1900
        1900 1900 0 0 40 40 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2720 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 40 40
        0 0 40 40 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2720 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1900_1927 :
    rowColumnCheck integerGrams directData pair1900 1927 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1927
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1927
      40 40 41 41 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1927
        1900 1927 0 0 40 41 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 41 41 40
        132 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2721 ordered_query2787
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_1953 :
    rowColumnCheck integerGrams directData pair1900 1953 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1953
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1953
      40 40 42 42 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1953
        1900 1953 0 0 40 42 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 42 40
        196 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2722 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_1978 :
    rowColumnCheck integerGrams directData pair1900 1978 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair1978
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair1978
      40 40 43 43 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair1978
        1900 1978 0 0 40 43 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 43 43 40
        192 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2723 ordered_query2921
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_2002 :
    rowColumnCheck integerGrams directData pair1900 2002 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair2002
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair2002
      40 40 44 44 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair2002
        1900 2002 0 0 40 44 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 44 44 40
        130 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2724 ordered_query2988
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_2025 :
    rowColumnCheck integerGrams directData pair1900 2025 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair2025
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair2025
      40 40 45 45 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair2025
        1900 2025 0 0 40 45 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 45 45 40
        162 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2725 ordered_query3055
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_2047 :
    rowColumnCheck integerGrams directData pair1900 2047 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair2047
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair2047
      40 40 46 46 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1900.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair2047
        1900 2047 0 0 40 46 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 46 46 40
        160 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2726 ordered_query3122
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1900_2068 :
    rowColumnCheck integerGrams directData pair1900 2068 = true := by
  apply row_decoded_column integerGrams directData pair1900 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1900 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1900 pair2068
      40 40 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1900.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1900 pair2068
        1900 2068 0 0 40 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1900 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 47 40
        144 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
