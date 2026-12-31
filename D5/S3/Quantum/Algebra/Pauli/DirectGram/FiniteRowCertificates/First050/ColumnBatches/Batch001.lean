/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050/ColumnBatches/Batch001.coefficient_2125_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2125_1717 :
    rowColumnCheck integerGrams directData pair2125 1717 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1717
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1717
      50 50 34 34 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1717
        2125 1717 0 0 50 34 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 34 34 50
        181 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3384 ordered_query2328
        mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1750 :
    rowColumnCheck integerGrams directData pair2125 1750 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1750
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1750
      50 50 35 35 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1750
        2125 1750 0 0 50 35 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 35 35 50
        245 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3385 ordered_query2395
        mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1782 :
    rowColumnCheck integerGrams directData pair2125 1782 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1782
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1782
      50 50 36 36 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2125.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1782
        2125 1782 0 0 50 36 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 36 36 50
        241 4 3 2 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3386 ordered_query2462
        mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0020 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2125_1813 :
    rowColumnCheck integerGrams directData pair2125 1813 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1813
      50 50 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2125.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1813
        2125 1813 0 0 50 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 37 37 50
        144 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3387 ordered_query2529
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2125_1843 :
    rowColumnCheck integerGrams directData pair2125 1843 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1843
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1843
      50 50 38 38 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2125.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1843
        2125 1843 0 0 50 38 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 38 50
        152 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3388 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2125_1872 :
    rowColumnCheck integerGrams directData pair2125 1872 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1872
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1872
      50 50 39 39 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2125.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1872
        2125 1872 0 0 50 39 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 39 39 50
        24 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3389 ordered_query2663
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2125_1900 :
    rowColumnCheck integerGrams directData pair2125 1900 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1900
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1900
      50 50 40 40 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2125.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1900
        2125 1900 0 0 50 40 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 40 50
        16 1 23 33 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3390 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0953 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2125_1927 :
    rowColumnCheck integerGrams directData pair2125 1927 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1927
      50 50 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1927
        2125 1927 0 0 50 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 41 41 50
        148 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3391 ordered_query2797
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_1953 :
    rowColumnCheck integerGrams directData pair2125 1953 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1953
      50 50 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1953
        2125 1953 0 0 50 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 42 42 50
        212 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3392 ordered_query2864
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_1978 :
    rowColumnCheck integerGrams directData pair2125 1978 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair1978
      50 50 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair1978
        2125 1978 0 0 50 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 43 43 50
        208 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3393 ordered_query2931
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2002 :
    rowColumnCheck integerGrams directData pair2125 2002 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2002
      50 50 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2002
        2125 2002 0 0 50 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 44 44 50
        146 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3394 ordered_query2998
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2025 :
    rowColumnCheck integerGrams directData pair2125 2025 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2025
      50 50 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2025
        2125 2025 0 0 50 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 45 45 50
        178 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3395 ordered_query3065
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2047 :
    rowColumnCheck integerGrams directData pair2125 2047 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2047
      50 50 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2047
        2125 2047 0 0 50 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 46 46 50
        176 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3396 ordered_query3132
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2068 :
    rowColumnCheck integerGrams directData pair2125 2068 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2068
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2068
      50 50 47 47 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2125.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2068
        2125 2068 0 0 50 47 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 47 50
        128 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3397 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2125_2088 :
    rowColumnCheck integerGrams directData pair2125 2088 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2088
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2088
      50 50 48 48 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2125.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2088
        2125 2088 0 0 50 48 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 48 50
        136 1 38 28 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3398 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1548 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2125_2107 :
    rowColumnCheck integerGrams directData pair2125 2107 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2107
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2107
      50 50 49 49 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2125.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2107
        2125 2107 0 0 50 49 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 49 50
        8 1 38 28 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3399 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1548 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2125_2125 :
    rowColumnCheck integerGrams directData pair2125 2125 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2125
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2125
      50 50 50 50 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2125.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2125
        2125 2125 0 0 50 50 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 50 50
        0 0 50 50 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3400 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2125_2142 :
    rowColumnCheck integerGrams directData pair2125 2142 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2142
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2142
      50 50 51 51 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2142
        2125 2142 0 0 50 51 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 51 51 50
        132 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3401 ordered_query3467
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_2158 :
    rowColumnCheck integerGrams directData pair2125 2158 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2158
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2158
      50 50 52 52 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2158
        2125 2158 0 0 50 52 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 52 50
        196 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3402 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_2173 :
    rowColumnCheck integerGrams directData pair2125 2173 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2173
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2173
      50 50 53 53 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2173
        2125 2173 0 0 50 53 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 53 50
        192 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3403 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_2187 :
    rowColumnCheck integerGrams directData pair2125 2187 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2187
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2187
      50 50 54 54 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2187
        2125 2187 0 0 50 54 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 54 50
        130 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3404 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_2200 :
    rowColumnCheck integerGrams directData pair2125 2200 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2200
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2200
      50 50 55 55 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2200
        2125 2200 0 0 50 55 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 55 55 50
        162 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3405 ordered_query3735
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_2212 :
    rowColumnCheck integerGrams directData pair2125 2212 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2212
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2212
      50 50 56 56 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2125.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2212
        2125 2212 0 0 50 56 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 56 56 50
        160 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3406 ordered_query3802
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2125_2223 :
    rowColumnCheck integerGrams directData pair2125 2223 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2223
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2223
      50 50 57 57 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2125.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2223
        2125 2223 0 0 50 57 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 57 57 50
        129 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3407 ordered_query3869
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2125_2233 :
    rowColumnCheck integerGrams directData pair2125 2233 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2233
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2233
      50 50 58 58 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2125.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2233
        2125 2233 0 0 50 58 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 58 50
        137 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3408 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2125_2242 :
    rowColumnCheck integerGrams directData pair2125 2242 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2242
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2242
      50 50 59 59 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2125.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2242
        2125 2242 0 0 50 59 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 59 59 50
        9 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3409 ordered_query4003
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2125_2250 :
    rowColumnCheck integerGrams directData pair2125 2250 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2250
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2250
      50 50 60 60 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2125.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2250
        2125 2250 0 0 50 60 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 60 50
        1 1 23 33 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3410 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0953 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2125_2257 :
    rowColumnCheck integerGrams directData pair2125 2257 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2257
      50 50 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2257
        2125 2257 0 0 50 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 61 61 50
        133 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3411 ordered_query4137
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2263 :
    rowColumnCheck integerGrams directData pair2125 2263 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2263
      50 50 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2263
        2125 2263 0 0 50 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 62 62 50
        197 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3412 ordered_query4204
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2268 :
    rowColumnCheck integerGrams directData pair2125 2268 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2268
      50 50 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2268
        2125 2268 0 0 50 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 63 63 50
        193 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3413 ordered_query4271
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2272 :
    rowColumnCheck integerGrams directData pair2125 2272 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2272
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2272
      50 50 64 64 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2272
        2125 2272 0 0 50 64 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 64 64 50
        131 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3414 ordered_query4338
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2275 :
    rowColumnCheck integerGrams directData pair2125 2275 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2275
      50 50 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2275
        2125 2275 0 0 50 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 65 65 50
        163 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3415 ordered_query4405
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2125_2277 :
    rowColumnCheck integerGrams directData pair2125 2277 = true := by
  apply row_decoded_column integerGrams directData pair2125 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2125 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2125 pair2277
      50 50 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query2125.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2125 pair2277
        2125 2277 0 0 50 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2125 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 66 66 50
        161 3 14 17 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3416 ordered_query4472
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
