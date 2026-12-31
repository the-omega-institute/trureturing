/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First059/ColumnBatches/Batch001.coefficient_2242_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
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

theorem coefficient_2242_1717 :
    rowColumnCheck integerGrams directData pair2242 1717 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1717
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1717
      59 59 34 34 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1717
        2242 1717 0 0 59 34 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3987 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 34 34 59
        188 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3987 ordered_query2337
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1750 :
    rowColumnCheck integerGrams directData pair2242 1750 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1750
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1750
      59 59 35 35 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1750
        2242 1750 0 0 59 35 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3988 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 35 35 59
        252 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3988 ordered_query2404
        First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1782 :
    rowColumnCheck integerGrams directData pair2242 1782 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1782
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1782
      59 59 36 36 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2242.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1782
        2242 1782 0 0 59 36 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3989 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 36 36 59
        248 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3989 ordered_query2471
        First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2242_1813 :
    rowColumnCheck integerGrams directData pair2242 1813 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1813
      59 59 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2242.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1813
        2242 1813 0 0 59 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3990 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 37 59
        153 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2242_1843 :
    rowColumnCheck integerGrams directData pair2242 1843 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1843
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1843
      59 59 38 38 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2242.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1843
        2242 1843 0 0 59 38 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3991 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 38 59
        145 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3991 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2242_1872 :
    rowColumnCheck integerGrams directData pair2242 1872 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1872
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1872
      59 59 39 39 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2242.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1872
        2242 1872 0 0 59 39 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3992 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 39 59
        17 1 32 22 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3992 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2242_1900 :
    rowColumnCheck integerGrams directData pair2242 1900 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1900
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1900
      59 59 40 40 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2242.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1900
        2242 1900 0 0 59 40 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3993 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 40 59
        25 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3993 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2242_1927 :
    rowColumnCheck integerGrams directData pair2242 1927 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1927
      59 59 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1927
        2242 1927 0 0 59 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3994 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 41 41 59
        157 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3994 ordered_query2806
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_1953 :
    rowColumnCheck integerGrams directData pair2242 1953 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1953
      59 59 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1953
        2242 1953 0 0 59 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3995 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 42 42 59
        221 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3995 ordered_query2873
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_1978 :
    rowColumnCheck integerGrams directData pair2242 1978 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair1978
      59 59 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair1978
        2242 1978 0 0 59 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3996 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 43 43 59
        217 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3996 ordered_query2940
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2002 :
    rowColumnCheck integerGrams directData pair2242 2002 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2002
      59 59 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2002
        2242 2002 0 0 59 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3997 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 44 59
        155 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3997 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2025 :
    rowColumnCheck integerGrams directData pair2242 2025 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2025
      59 59 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2025
        2242 2025 0 0 59 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3998 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 45 59
        187 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2047 :
    rowColumnCheck integerGrams directData pair2242 2047 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2047
      59 59 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2047
        2242 2047 0 0 59 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3999 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 46 46 59
        185 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3999 ordered_query3141
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2068 :
    rowColumnCheck integerGrams directData pair2242 2068 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2068
      59 59 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2242.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2068
        2242 2068 0 0 59 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 47 59
        137 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2242_2088 :
    rowColumnCheck integerGrams directData pair2242 2088 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2088
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2088
      59 59 48 48 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2242.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2088
        2242 2088 0 0 59 48 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 48 59
        129 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4001 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2242_2107 :
    rowColumnCheck integerGrams directData pair2242 2107 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2107
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2107
      59 59 49 49 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2242.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2107
        2242 2107 0 0 59 49 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 49 59
        1 1 32 22 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4002 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2242_2125 :
    rowColumnCheck integerGrams directData pair2242 2125 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2125
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2125
      59 59 50 50 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2242.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2125
        2242 2125 0 0 59 50 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 50 59
        9 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4003 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2242_2142 :
    rowColumnCheck integerGrams directData pair2242 2142 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2142
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2142
      59 59 51 51 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2142
        2242 2142 0 0 59 51 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 51 51 59
        141 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4004 ordered_query3476
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2158 :
    rowColumnCheck integerGrams directData pair2242 2158 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2158
      59 59 52 52 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2158
        2242 2158 0 0 59 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 52 52 59
        205 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4005 ordered_query3543
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2173 :
    rowColumnCheck integerGrams directData pair2242 2173 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2173
      59 59 53 53 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2173
        2242 2173 0 0 59 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 53 53 59
        201 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4006 ordered_query3610
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2187 :
    rowColumnCheck integerGrams directData pair2242 2187 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2187
      59 59 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2187
        2242 2187 0 0 59 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 54 59
        139 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4007 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2200 :
    rowColumnCheck integerGrams directData pair2242 2200 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2200
      59 59 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2200
        2242 2200 0 0 59 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 55 59
        171 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4008 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2212 :
    rowColumnCheck integerGrams directData pair2242 2212 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2212
      59 59 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query2242.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2212
        2242 2212 0 0 59 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 56 56 59
        169 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4009 ordered_query3811
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2242_2223 :
    rowColumnCheck integerGrams directData pair2242 2223 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2223
      59 59 57 57 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2242.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2223
        2242 2223 0 0 59 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 57 59
        136 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4010 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2242_2233 :
    rowColumnCheck integerGrams directData pair2242 2233 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2233
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2233
      59 59 58 58 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2242.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2233
        2242 2233 0 0 59 58 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 58 59
        128 1 29 39 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4011 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2242_2242 :
    rowColumnCheck integerGrams directData pair2242 2242 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2242
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2242
      59 59 59 59 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2242.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2242
        2242 2242 0 0 59 59 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 59 59
        0 0 59 59 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4012 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2242_2250 :
    rowColumnCheck integerGrams directData pair2242 2250 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2250
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2250
      59 59 60 60 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2242.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2250
        2242 2250 0 0 59 60 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 60 59
        8 1 29 39 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4013 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2242_2257 :
    rowColumnCheck integerGrams directData pair2242 2257 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2257
      59 59 61 61 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2257
        2242 2257 0 0 59 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 61 61 59
        140 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4014 ordered_query4146
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_2263 :
    rowColumnCheck integerGrams directData pair2242 2263 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2263
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2263
      59 59 62 62 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2263
        2242 2263 0 0 59 62 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 62 62 59
        204 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4015 ordered_query4213
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_2268 :
    rowColumnCheck integerGrams directData pair2242 2268 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2268
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2268
      59 59 63 63 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2268
        2242 2268 0 0 59 63 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 63 59
        200 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4016 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_2272 :
    rowColumnCheck integerGrams directData pair2242 2272 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2272
      59 59 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2272
        2242 2272 0 0 59 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 64 59
        138 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4017 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_2275 :
    rowColumnCheck integerGrams directData pair2242 2275 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2275
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2275
      59 59 65 65 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2275
        2242 2275 0 0 59 65 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 65 59
        170 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4018 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2242_2277 :
    rowColumnCheck integerGrams directData pair2242 2277 = true := by
  apply row_decoded_column integerGrams directData pair2242 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2242 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2242 pair2277
      59 59 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2242.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2242 pair2277
        2242 2277 0 0 59 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2242 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 66 59
        168 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4019 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
