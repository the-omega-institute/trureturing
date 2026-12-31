/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First060/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First060/ColumnBatches/Batch001.coefficient_2250_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2250_1717 :
    rowColumnCheck integerGrams directData pair2250 1717 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1717
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1717
      60 60 34 34 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1717
        2250 1717 0 0 60 34 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 34 34 60
        180 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4054 ordered_query2338
        First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1750 :
    rowColumnCheck integerGrams directData pair2250 1750 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1750
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1750
      60 60 35 35 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1750
        2250 1750 0 0 60 35 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 35 35 60
        244 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4055 ordered_query2405
        First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1782 :
    rowColumnCheck integerGrams directData pair2250 1782 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1782
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1782
      60 60 36 36 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2250.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1782
        2250 1782 0 0 60 36 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 36 36 60
        240 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4056 ordered_query2472
        First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2250_1813 :
    rowColumnCheck integerGrams directData pair2250 1813 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1813
      60 60 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2250.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1813
        2250 1813 0 0 60 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 37 60
        145 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2250_1843 :
    rowColumnCheck integerGrams directData pair2250 1843 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1843
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1843
      60 60 38 38 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2250.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1843
        2250 1843 0 0 60 38 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 38 60
        153 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4058 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2250_1872 :
    rowColumnCheck integerGrams directData pair2250 1872 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1872
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1872
      60 60 39 39 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2250.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1872
        2250 1872 0 0 60 39 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 39 60
        25 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4059 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2250_1900 :
    rowColumnCheck integerGrams directData pair2250 1900 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1900
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1900
      60 60 40 40 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2250.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1900
        2250 1900 0 0 60 40 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 40 60
        17 1 33 23 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4060 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2250_1927 :
    rowColumnCheck integerGrams directData pair2250 1927 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1927
      60 60 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1927
        2250 1927 0 0 60 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 41 41 60
        149 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4061 ordered_query2807
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_1953 :
    rowColumnCheck integerGrams directData pair2250 1953 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1953
      60 60 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1953
        2250 1953 0 0 60 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 42 42 60
        213 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4062 ordered_query2874
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_1978 :
    rowColumnCheck integerGrams directData pair2250 1978 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair1978
      60 60 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair1978
        2250 1978 0 0 60 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 43 43 60
        209 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4063 ordered_query2941
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2002 :
    rowColumnCheck integerGrams directData pair2250 2002 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2002
      60 60 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2002
        2250 2002 0 0 60 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 44 60
        147 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2025 :
    rowColumnCheck integerGrams directData pair2250 2025 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2025
      60 60 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2025
        2250 2025 0 0 60 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 45 60
        179 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2047 :
    rowColumnCheck integerGrams directData pair2250 2047 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2047
      60 60 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2047
        2250 2047 0 0 60 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 46 60
        177 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4066 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2068 :
    rowColumnCheck integerGrams directData pair2250 2068 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2068
      60 60 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2250.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2068
        2250 2068 0 0 60 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 47 60
        129 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2250_2088 :
    rowColumnCheck integerGrams directData pair2250 2088 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2088
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2088
      60 60 48 48 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2250.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2088
        2250 2088 0 0 60 48 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 48 60
        137 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4068 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2250_2107 :
    rowColumnCheck integerGrams directData pair2250 2107 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2107
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2107
      60 60 49 49 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2250.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2107
        2250 2107 0 0 60 49 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 49 60
        9 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4069 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2250_2125 :
    rowColumnCheck integerGrams directData pair2250 2125 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2125
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2125
      60 60 50 50 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2250.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2125
        2250 2125 0 0 60 50 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 50 60
        1 1 33 23 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4070 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1343 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2250_2142 :
    rowColumnCheck integerGrams directData pair2250 2142 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2142
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2142
      60 60 51 51 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2142
        2250 2142 0 0 60 51 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 51 51 60
        133 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4071 ordered_query3477
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2158 :
    rowColumnCheck integerGrams directData pair2250 2158 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2158
      60 60 52 52 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2158
        2250 2158 0 0 60 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 52 52 60
        197 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4072 ordered_query3544
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2173 :
    rowColumnCheck integerGrams directData pair2250 2173 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2173
      60 60 53 53 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2173
        2250 2173 0 0 60 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 53 53 60
        193 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4073 ordered_query3611
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2187 :
    rowColumnCheck integerGrams directData pair2250 2187 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2187
      60 60 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2187
        2250 2187 0 0 60 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 54 60
        131 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2200 :
    rowColumnCheck integerGrams directData pair2250 2200 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2200
      60 60 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2200
        2250 2200 0 0 60 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 55 60
        163 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2212 :
    rowColumnCheck integerGrams directData pair2250 2212 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2212
      60 60 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query2250.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2212
        2250 2212 0 0 60 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 56 60
        161 3 16 15 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4076 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2250_2223 :
    rowColumnCheck integerGrams directData pair2250 2223 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2223
      60 60 57 57 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2250.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2223
        2250 2223 0 0 60 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 57 60
        128 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2250_2233 :
    rowColumnCheck integerGrams directData pair2250 2233 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2233
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2233
      60 60 58 58 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2250.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2233
        2250 2233 0 0 60 58 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 58 60
        136 1 39 29 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4078 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1589 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2250_2242 :
    rowColumnCheck integerGrams directData pair2250 2242 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2242
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2242
      60 60 59 59 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2250.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2242
        2250 2242 0 0 60 59 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 59 60
        8 1 39 29 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4079 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1589 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2250_2250 :
    rowColumnCheck integerGrams directData pair2250 2250 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2250
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2250
      60 60 60 60 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2250.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2250
        2250 2250 0 0 60 60 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 60 60
        0 0 60 60 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4080 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2250_2257 :
    rowColumnCheck integerGrams directData pair2250 2257 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2257
      60 60 61 61 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2257
        2250 2257 0 0 60 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 61 60
        132 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4081 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_2263 :
    rowColumnCheck integerGrams directData pair2250 2263 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2263
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2263
      60 60 62 62 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2263
        2250 2263 0 0 60 62 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 62 60
        196 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4082 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_2268 :
    rowColumnCheck integerGrams directData pair2250 2268 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2268
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2268
      60 60 63 63 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2268
        2250 2268 0 0 60 63 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 63 60
        192 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4083 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_2272 :
    rowColumnCheck integerGrams directData pair2250 2272 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2272
      60 60 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2272
        2250 2272 0 0 60 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 64 60
        130 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4084 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_2275 :
    rowColumnCheck integerGrams directData pair2250 2275 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2275
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2275
      60 60 65 65 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2275
        2250 2275 0 0 60 65 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 65 65 60
        162 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4085 ordered_query4415
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2250_2277 :
    rowColumnCheck integerGrams directData pair2250 2277 = true := by
  apply row_decoded_column integerGrams directData pair2250 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2250 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2250 pair2277
      60 60 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2250.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2250 pair2277
        2250 2277 0 0 60 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2250 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 66 66 60
        160 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4086 ordered_query4482
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
