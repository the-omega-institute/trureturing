/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First058/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First058/ColumnBatches/Batch001.coefficient_2233_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2233_1717 :
    rowColumnCheck integerGrams directData pair2233 1717 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1717
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1717
      58 58 34 34 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1717
        2233 1717 0 0 58 34 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3920 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 34 34 58
        60 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3920 ordered_query2336
        First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1750 :
    rowColumnCheck integerGrams directData pair2233 1750 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1750
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1750
      58 58 35 35 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1750
        2233 1750 0 0 58 35 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3921 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 35 35 58
        124 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3921 ordered_query2403
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1782 :
    rowColumnCheck integerGrams directData pair2233 1782 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1782
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1782
      58 58 36 36 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2233.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1782
        2233 1782 0 0 58 36 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3922 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 36 36 58
        120 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3922 ordered_query2470
        First066Data.first066_mixed_map120 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2233_1813 :
    rowColumnCheck integerGrams directData pair2233 1813 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1813
      58 58 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2233.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1813
        2233 1813 0 0 58 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3923 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 37 58
        25 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2233_1843 :
    rowColumnCheck integerGrams directData pair2233 1843 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1843
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1843
      58 58 38 38 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2233.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1843
        2233 1843 0 0 58 38 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3924 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 38 58
        17 1 31 21 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3924 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2233_1872 :
    rowColumnCheck integerGrams directData pair2233 1872 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1872
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1872
      58 58 39 39 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2233.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1872
        2233 1872 0 0 58 39 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3925 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 39 58
        145 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3925 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2233_1900 :
    rowColumnCheck integerGrams directData pair2233 1900 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1900
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1900
      58 58 40 40 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2233.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1900
        2233 1900 0 0 58 40 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3926 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 40 58
        153 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3926 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2233_1927 :
    rowColumnCheck integerGrams directData pair2233 1927 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1927
      58 58 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1927
        2233 1927 0 0 58 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3927 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 41 41 58
        29 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3927 ordered_query2805
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_1953 :
    rowColumnCheck integerGrams directData pair2233 1953 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1953
      58 58 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1953
        2233 1953 0 0 58 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3928 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 42 42 58
        93 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3928 ordered_query2872
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_1978 :
    rowColumnCheck integerGrams directData pair2233 1978 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair1978
      58 58 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair1978
        2233 1978 0 0 58 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3929 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 43 43 58
        89 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3929 ordered_query2939
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2002 :
    rowColumnCheck integerGrams directData pair2233 2002 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2002
      58 58 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2002
        2233 2002 0 0 58 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3930 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 44 58
        27 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3930 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2025 :
    rowColumnCheck integerGrams directData pair2233 2025 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2025
      58 58 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2025
        2233 2025 0 0 58 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3931 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 45 58
        59 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2047 :
    rowColumnCheck integerGrams directData pair2233 2047 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2047
      58 58 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2047
        2233 2047 0 0 58 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3932 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 46 46 58
        57 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3932 ordered_query3140
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2068 :
    rowColumnCheck integerGrams directData pair2233 2068 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2068
      58 58 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2233.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2068
        2233 2068 0 0 58 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3933 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 47 58
        9 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2233_2088 :
    rowColumnCheck integerGrams directData pair2233 2088 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2088
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2088
      58 58 48 48 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2233.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2088
        2233 2088 0 0 58 48 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3934 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 48 58
        1 1 31 21 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3934 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2233_2107 :
    rowColumnCheck integerGrams directData pair2233 2107 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2107
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2107
      58 58 49 49 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2233.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2107
        2233 2107 0 0 58 49 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3935 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 49 58
        129 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3935 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2233_2125 :
    rowColumnCheck integerGrams directData pair2233 2125 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2125
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2125
      58 58 50 50 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2233.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2125
        2233 2125 0 0 58 50 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3936 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 50 58
        137 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3936 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2233_2142 :
    rowColumnCheck integerGrams directData pair2233 2142 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2142
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2142
      58 58 51 51 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2142
        2233 2142 0 0 58 51 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3937 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 51 51 58
        13 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3937 ordered_query3475
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2158 :
    rowColumnCheck integerGrams directData pair2233 2158 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2158
      58 58 52 52 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2158
        2233 2158 0 0 58 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 52 52 58
        77 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3938 ordered_query3542
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2173 :
    rowColumnCheck integerGrams directData pair2233 2173 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2173
      58 58 53 53 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2173
        2233 2173 0 0 58 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3939 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 53 53 58
        73 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3939 ordered_query3609
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2187 :
    rowColumnCheck integerGrams directData pair2233 2187 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2187
      58 58 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2187
        2233 2187 0 0 58 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3940 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 54 58
        11 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3940 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2200 :
    rowColumnCheck integerGrams directData pair2233 2200 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2200
      58 58 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2200
        2233 2200 0 0 58 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3941 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 55 58
        43 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2212 :
    rowColumnCheck integerGrams directData pair2233 2212 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2212
      58 58 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query2233.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2212
        2233 2212 0 0 58 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3942 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 56 58
        41 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3942 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2233_2223 :
    rowColumnCheck integerGrams directData pair2233 2223 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2223
      58 58 57 57 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2233.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2223
        2233 2223 0 0 58 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3943 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 57 58
        8 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3943 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2233_2233 :
    rowColumnCheck integerGrams directData pair2233 2233 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2233
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2233
      58 58 58 58 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2233.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2233
        2233 2233 0 0 58 58 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3944 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 58 58
        0 0 58 58 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3944 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2233_2242 :
    rowColumnCheck integerGrams directData pair2233 2242 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2242
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2242
      58 58 59 59 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2233.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2242
        2233 2242 0 0 58 59 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 59 58
        128 1 39 29 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3945 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1589 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2233_2250 :
    rowColumnCheck integerGrams directData pair2233 2250 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2250
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2250
      58 58 60 60 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2233.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2250
        2233 2250 0 0 58 60 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 60 58
        136 1 29 39 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3946 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2233_2257 :
    rowColumnCheck integerGrams directData pair2233 2257 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2257
      58 58 61 61 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2257
        2233 2257 0 0 58 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3947 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 61 58
        12 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3947 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_2263 :
    rowColumnCheck integerGrams directData pair2233 2263 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2263
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2263
      58 58 62 62 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2263
        2233 2263 0 0 58 62 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3948 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 62 58
        76 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3948 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_2268 :
    rowColumnCheck integerGrams directData pair2233 2268 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2268
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2268
      58 58 63 63 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2268
        2233 2268 0 0 58 63 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3949 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 63 58
        72 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3949 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_2272 :
    rowColumnCheck integerGrams directData pair2233 2272 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2272
      58 58 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2272
        2233 2272 0 0 58 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3950 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 64 58
        10 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3950 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_2275 :
    rowColumnCheck integerGrams directData pair2233 2275 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2275
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2275
      58 58 65 65 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2275
        2233 2275 0 0 58 65 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3951 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 65 65 58
        42 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3951 ordered_query4413
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2233_2277 :
    rowColumnCheck integerGrams directData pair2233 2277 = true := by
  apply row_decoded_column integerGrams directData pair2233 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2233 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2233 pair2277
      58 58 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2233.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2233 pair2277
        2233 2277 0 0 58 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2233 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3952 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 66 66 58
        40 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3952 ordered_query4480
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
