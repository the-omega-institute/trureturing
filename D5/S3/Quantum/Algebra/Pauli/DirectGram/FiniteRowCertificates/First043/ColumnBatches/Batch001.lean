/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch001.coefficient_1978_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1978_1717 :
    rowColumnCheck integerGrams directData pair1978 1717 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1717
      43 43 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1717
        1978 1717 0 0 43 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2915 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 34 34 43
        101 3 10 3 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2915 ordered_query2321
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_1750 :
    rowColumnCheck integerGrams directData pair1978 1750 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1750
      43 43 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1750
        1978 1750 0 0 43 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 35 35 43
        37 3 10 3 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2916 ordered_query2388
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0183 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_1782 :
    rowColumnCheck integerGrams directData pair1978 1782 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1782
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1782
      43 43 36 36 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1782
        1978 1782 0 0 43 36 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 36 36 43
        33 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2917 ordered_query2455
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_1813 :
    rowColumnCheck integerGrams directData pair1978 1813 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1813
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1813
      43 43 37 37 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1978.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1813
        1978 1813 0 0 43 37 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2918 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 37 43
        64 1 17 7 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2918 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0687 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1978_1843 :
    rowColumnCheck integerGrams directData pair1978 1843 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1843
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1843
      43 43 38 38 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1843
        1978 1843 0 0 43 38 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 38 38 43
        72 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2919 ordered_query2589
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_1872 :
    rowColumnCheck integerGrams directData pair1978 1872 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1872
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1872
      43 43 39 39 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1872
        1978 1872 0 0 43 39 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2920 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 39 39 43
        200 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2920 ordered_query2656
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_1900 :
    rowColumnCheck integerGrams directData pair1978 1900 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1900
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1900
      43 43 40 40 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1900
        1978 1900 0 0 43 40 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2921 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 40 43
        192 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2921 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_1927 :
    rowColumnCheck integerGrams directData pair1978 1927 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1927
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1927
      43 43 41 41 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1978.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1927
        1978 1927 0 0 43 41 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2922 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 41 43
        68 1 37 27 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2922 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1507 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1978_1953 :
    rowColumnCheck integerGrams directData pair1978 1953 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1953
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1953
      43 43 42 42 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1978.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1953
        1978 1953 0 0 43 42 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2923 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 42 43
        4 1 37 27 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2923 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1507 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1978_1978 :
    rowColumnCheck integerGrams directData pair1978 1978 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair1978
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair1978
      43 43 43 43 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1978.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair1978
        1978 1978 0 0 43 43 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2924 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 43 43
        0 0 43 43 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2924 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1978_2002 :
    rowColumnCheck integerGrams directData pair1978 2002 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2002
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2002
      43 43 44 44 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2002
        1978 2002 0 0 43 44 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2925 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 44 43
        66 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2925 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_2025 :
    rowColumnCheck integerGrams directData pair1978 2025 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2025
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2025
      43 43 45 45 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2025
        1978 2025 0 0 43 45 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2926 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 45 43
        98 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2926 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_2047 :
    rowColumnCheck integerGrams directData pair1978 2047 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2047
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2047
      43 43 46 46 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1978.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2047
        1978 2047 0 0 43 46 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2927 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 46 43
        96 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2927 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1978_2068 :
    rowColumnCheck integerGrams directData pair1978 2068 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2068
      43 43 47 47 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1978.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2068
        1978 2068 0 0 43 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2928 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 47 47 43
        80 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2928 ordered_query3192
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1978_2088 :
    rowColumnCheck integerGrams directData pair1978 2088 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2088
      43 43 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2088
        1978 2088 0 0 43 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2929 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 48 48 43
        88 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2929 ordered_query3259
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2107 :
    rowColumnCheck integerGrams directData pair1978 2107 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2107
      43 43 49 49 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2107
        1978 2107 0 0 43 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2930 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 49 49 43
        216 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2930 ordered_query3326
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2125 :
    rowColumnCheck integerGrams directData pair1978 2125 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2125
      43 43 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2125
        1978 2125 0 0 43 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2931 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 50 50 43
        208 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2931 ordered_query3393
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2142 :
    rowColumnCheck integerGrams directData pair1978 2142 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2142
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2142
      43 43 51 51 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1978.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2142
        1978 2142 0 0 43 51 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2932 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 51 51 43
        84 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2932 ordered_query3460
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1978_2158 :
    rowColumnCheck integerGrams directData pair1978 2158 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2158
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2158
      43 43 52 52 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1978.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2158
        1978 2158 0 0 43 52 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2933 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 52 43
        20 2 27 22 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2933 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1978_2173 :
    rowColumnCheck integerGrams directData pair1978 2173 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2173
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2173
      43 43 53 53 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1978.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2173
        1978 2173 0 0 43 53 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2934 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 53 43
        16 1 36 26 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2934 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1466 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1978_2187 :
    rowColumnCheck integerGrams directData pair1978 2187 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2187
      43 43 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2187
        1978 2187 0 0 43 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2935 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 54 54 43
        82 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2935 ordered_query3661
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2200 :
    rowColumnCheck integerGrams directData pair1978 2200 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2200
      43 43 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2200
        1978 2200 0 0 43 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2936 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 55 55 43
        114 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2936 ordered_query3728
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2212 :
    rowColumnCheck integerGrams directData pair1978 2212 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2212
      43 43 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2212
        1978 2212 0 0 43 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2937 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 56 56 43
        112 3 16 15 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2937 ordered_query3795
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0303 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2223 :
    rowColumnCheck integerGrams directData pair1978 2223 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2223
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2223
      43 43 57 57 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1978.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2223
        1978 2223 0 0 43 57 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2938 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 57 43
        81 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2938 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1978_2233 :
    rowColumnCheck integerGrams directData pair1978 2233 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2233
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2233
      43 43 58 58 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2233
        1978 2233 0 0 43 58 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2939 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 58 58 43
        89 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2939 ordered_query3929
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2242 :
    rowColumnCheck integerGrams directData pair1978 2242 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2242
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2242
      43 43 59 59 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2242
        1978 2242 0 0 43 59 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2940 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 59 59 43
        217 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2940 ordered_query3996
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2250 :
    rowColumnCheck integerGrams directData pair1978 2250 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2250
      43 43 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2250
        1978 2250 0 0 43 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2941 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 60 60 43
        209 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2941 ordered_query4063
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2257 :
    rowColumnCheck integerGrams directData pair1978 2257 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2257
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2257
      43 43 61 61 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1978.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2257
        1978 2257 0 0 43 61 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2942 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 61 43
        85 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2942 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1978_2263 :
    rowColumnCheck integerGrams directData pair1978 2263 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2263
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2263
      43 43 62 62 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1978.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2263
        1978 2263 0 0 43 62 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2943 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 62 43
        21 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query2943 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1978_2268 :
    rowColumnCheck integerGrams directData pair1978 2268 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2268
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2268
      43 43 63 63 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1978.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2268
        1978 2268 0 0 43 63 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2944 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 63 43
        17 1 26 36 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query2944 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1076 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1978_2272 :
    rowColumnCheck integerGrams directData pair1978 2272 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2272
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2272
      43 43 64 64 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2272
        1978 2272 0 0 43 64 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 64 64 43
        83 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2945 ordered_query4331
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1978_2275 :
    rowColumnCheck integerGrams directData pair1978 2275 = true := by
  apply row_decoded_column integerGrams directData pair1978 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1978 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1978 pair2275
      43 43 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query1978.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1978 pair2275
        1978 2275 0 0 43 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1978 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2946 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 65 65 43
        115 3 14 17 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2946 ordered_query4398
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0269 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
