/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch001.coefficient_1243_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1243_1717 :
    rowColumnCheck integerGrams directData pair1243 1717 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1717
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1717
      22 22 34 34 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1243.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1717
        1243 1717 0 0 22 34 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 34 22
        102 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1508 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1243_1750 :
    rowColumnCheck integerGrams directData pair1243 1750 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1750
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1750
      22 22 35 35 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1243.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1750
        1243 1750 0 0 22 35 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 35 22
        38 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1243_1782 :
    rowColumnCheck integerGrams directData pair1243 1782 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1782
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1782
      22 22 36 36 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1243.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1782
        1243 1782 0 0 22 36 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 36 22
        34 1 26 36 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1510 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1076 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1243_1813 :
    rowColumnCheck integerGrams directData pair1243 1813 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1813
      22 22 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1243.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1813
        1243 1813 0 0 22 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 37 37 22
        67 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1511 ordered_query2501
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1243_1843 :
    rowColumnCheck integerGrams directData pair1243 1843 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1843
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1843
      22 22 38 38 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1843
        1243 1843 0 0 22 38 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 38 38 22
        75 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1512 ordered_query2568
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_1872 :
    rowColumnCheck integerGrams directData pair1243 1872 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1872
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1872
      22 22 39 39 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1872
        1243 1872 0 0 22 39 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1513 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 39 39 22
        203 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1513 ordered_query2635
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_1900 :
    rowColumnCheck integerGrams directData pair1243 1900 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1900
      22 22 40 40 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1900
        1243 1900 0 0 22 40 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 40 40 22
        195 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1514 ordered_query2702
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_1927 :
    rowColumnCheck integerGrams directData pair1243 1927 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1927
      22 22 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1927
        1243 1927 0 0 22 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 41 41 22
        71 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1515 ordered_query2769
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_1953 :
    rowColumnCheck integerGrams directData pair1243 1953 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1953
      22 22 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1953
        1243 1953 0 0 22 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 42 42 22
        7 3 4 9 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1516 ordered_query2836
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_1978 :
    rowColumnCheck integerGrams directData pair1243 1978 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair1978
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair1978
      22 22 43 43 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair1978
        1243 1978 0 0 22 43 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 43 22
        3 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1517 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_2002 :
    rowColumnCheck integerGrams directData pair1243 2002 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2002
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2002
      22 22 44 44 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2002
        1243 2002 0 0 22 44 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 44 44 22
        65 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1518 ordered_query2970
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_2025 :
    rowColumnCheck integerGrams directData pair1243 2025 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2025
      22 22 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2025
        1243 2025 0 0 22 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 45 45 22
        97 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1519 ordered_query3037
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2047 :
    rowColumnCheck integerGrams directData pair1243 2047 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2047
      22 22 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2047
        1243 2047 0 0 22 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 46 46 22
        99 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1520 ordered_query3104
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2068 :
    rowColumnCheck integerGrams directData pair1243 2068 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2068
      22 22 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1243.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2068
        1243 2068 0 0 22 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1521 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 47 47 22
        83 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1521 ordered_query3171
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1243_2088 :
    rowColumnCheck integerGrams directData pair1243 2088 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2088
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2088
      22 22 48 48 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2088
        1243 2088 0 0 22 48 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 48 48 22
        91 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1522 ordered_query3238
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_2107 :
    rowColumnCheck integerGrams directData pair1243 2107 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2107
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2107
      22 22 49 49 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2107
        1243 2107 0 0 22 49 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 49 49 22
        219 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1523 ordered_query3305
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_2125 :
    rowColumnCheck integerGrams directData pair1243 2125 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2125
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2125
      22 22 50 50 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2125
        1243 2125 0 0 22 50 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 50 50 22
        211 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1524 ordered_query3372
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_2142 :
    rowColumnCheck integerGrams directData pair1243 2142 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2142
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2142
      22 22 51 51 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2142
        1243 2142 0 0 22 51 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 51 51 22
        87 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1525 ordered_query3439
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2158 :
    rowColumnCheck integerGrams directData pair1243 2158 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2158
      22 22 52 52 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2158
        1243 2158 0 0 22 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 52 52 22
        23 3 4 9 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1526 ordered_query3506
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2173 :
    rowColumnCheck integerGrams directData pair1243 2173 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2173
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2173
      22 22 53 53 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2173
        1243 2173 0 0 22 53 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 53 53 22
        19 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1527 ordered_query3573
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_2187 :
    rowColumnCheck integerGrams directData pair1243 2187 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2187
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2187
      22 22 54 54 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2187
        1243 2187 0 0 22 54 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 54 54 22
        81 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1528 ordered_query3640
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_2200 :
    rowColumnCheck integerGrams directData pair1243 2200 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2200
      22 22 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2200
        1243 2200 0 0 22 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 55 55 22
        113 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1529 ordered_query3707
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2212 :
    rowColumnCheck integerGrams directData pair1243 2212 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2212
      22 22 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2212
        1243 2212 0 0 22 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 56 56 22
        115 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1530 ordered_query3774
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2223 :
    rowColumnCheck integerGrams directData pair1243 2223 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2223
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2223
      22 22 57 57 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1243.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2223
        1243 2223 0 0 22 57 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 57 57 22
        82 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1531 ordered_query3841
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1243_2233 :
    rowColumnCheck integerGrams directData pair1243 2233 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2233
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2233
      22 22 58 58 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2233
        1243 2233 0 0 22 58 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 58 58 22
        90 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1532 ordered_query3908
        mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_2242 :
    rowColumnCheck integerGrams directData pair1243 2242 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2242
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2242
      22 22 59 59 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2242
        1243 2242 0 0 22 59 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 59 59 22
        218 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1533 ordered_query3975
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_2250 :
    rowColumnCheck integerGrams directData pair1243 2250 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2250
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2250
      22 22 60 60 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1243.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2250
        1243 2250 0 0 22 60 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 60 60 22
        210 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1534 ordered_query4042
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1243_2257 :
    rowColumnCheck integerGrams directData pair1243 2257 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2257
      22 22 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2257
        1243 2257 0 0 22 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 61 61 22
        86 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1535 ordered_query4109
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2263 :
    rowColumnCheck integerGrams directData pair1243 2263 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2263
      22 22 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query1243.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2263
        1243 2263 0 0 22 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 62 62 22
        22 3 4 9 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1536 ordered_query4176
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1243_2268 :
    rowColumnCheck integerGrams directData pair1243 2268 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2268
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2268
      22 22 63 63 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2268
        1243 2268 0 0 22 63 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 63 22
        18 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1537 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1243_2272 :
    rowColumnCheck integerGrams directData pair1243 2272 = true := by
  apply row_decoded_column integerGrams directData pair1243 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1243 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1243 pair2272
      22 22 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1243.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1243 pair2272
        1243 2272 0 0 22 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1243 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 64 64 22
        80 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1538 ordered_query4310
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
