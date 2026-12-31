/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch001.coefficient_1813_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1813_1717 :
    rowColumnCheck integerGrams directData pair1813 1717 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1717
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1717
      37 37 34 34 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1717
        1813 1717 0 0 37 34 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2513 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 34 37
        37 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2513 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1750 :
    rowColumnCheck integerGrams directData pair1813 1750 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1750
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1750
      37 37 35 35 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1750
        1813 1750 0 0 37 35 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 35 37
        101 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2514 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1782 :
    rowColumnCheck integerGrams directData pair1813 1782 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1782
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1782
      37 37 36 36 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1813.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1782
        1813 1782 0 0 37 36 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 36 37
        97 3 7 2 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2515 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0128 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1813_1813 :
    rowColumnCheck integerGrams directData pair1813 1813 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1813
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1813
      37 37 37 37 92080178665131936392628204690
      74977988030734309407371795310
      pair_query1813.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1813
        1813 1813 0 0 37 37 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 37 37
        0 0 37 37 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query2516 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2516 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_1813_1843 :
    rowColumnCheck integerGrams directData pair1813 1843 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1843
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1843
      37 37 38 38 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1843
        1813 1843 0 0 37 38 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 38 37
        8 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2517 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_1872 :
    rowColumnCheck integerGrams directData pair1813 1872 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1872
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1872
      37 37 39 39 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1872
        1813 1872 0 0 37 39 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 39 37
        136 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2518 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_1900 :
    rowColumnCheck integerGrams directData pair1813 1900 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1900
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1900
      37 37 40 40 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1900
        1813 1900 0 0 37 40 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 40 37
        128 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2519 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_1927 :
    rowColumnCheck integerGrams directData pair1813 1927 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1927
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1927
      37 37 41 41 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1927
        1813 1927 0 0 37 41 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 41 37
        4 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2520 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_1953 :
    rowColumnCheck integerGrams directData pair1813 1953 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1953
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1953
      37 37 42 42 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1953
        1813 1953 0 0 37 42 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2521 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 42 37
        68 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2521 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_1978 :
    rowColumnCheck integerGrams directData pair1813 1978 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair1978
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair1978
      37 37 43 43 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair1978
        1813 1978 0 0 37 43 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 43 37
        64 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2522 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_2002 :
    rowColumnCheck integerGrams directData pair1813 2002 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2002
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2002
      37 37 44 44 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2002
        1813 2002 0 0 37 44 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 44 37
        2 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2523 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_2025 :
    rowColumnCheck integerGrams directData pair1813 2025 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2025
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2025
      37 37 45 45 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2025
        1813 2025 0 0 37 45 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 45 37
        34 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_2047 :
    rowColumnCheck integerGrams directData pair1813 2047 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2047
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2047
      37 37 46 46 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1813.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2047
        1813 2047 0 0 37 46 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 46 37
        32 1 7 17 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0297 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1813_2068 :
    rowColumnCheck integerGrams directData pair1813 2068 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2068
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2068
      37 37 47 47 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query1813.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2068
        1813 2068 0 0 37 47 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 47 37
        16 1 30 20 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1220 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_1813_2088 :
    rowColumnCheck integerGrams directData pair1813 2088 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2088
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2088
      37 37 48 48 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2088
        1813 2088 0 0 37 48 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 48 37
        24 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2107 :
    rowColumnCheck integerGrams directData pair1813 2107 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2107
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2107
      37 37 49 49 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2107
        1813 2107 0 0 37 49 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 49 37
        152 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2125 :
    rowColumnCheck integerGrams directData pair1813 2125 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2125
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2125
      37 37 50 50 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2125
        1813 2125 0 0 37 50 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 50 37
        144 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2142 :
    rowColumnCheck integerGrams directData pair1813 2142 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2142
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2142
      37 37 51 51 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2142
        1813 2142 0 0 37 51 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 51 37
        20 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2158 :
    rowColumnCheck integerGrams directData pair1813 2158 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2158
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2158
      37 37 52 52 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2158
        1813 2158 0 0 37 52 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 52 37
        84 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2173 :
    rowColumnCheck integerGrams directData pair1813 2173 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2173
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2173
      37 37 53 53 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2173
        1813 2173 0 0 37 53 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 53 37
        80 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2187 :
    rowColumnCheck integerGrams directData pair1813 2187 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2187
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2187
      37 37 54 54 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2187
        1813 2187 0 0 37 54 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 54 37
        18 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2200 :
    rowColumnCheck integerGrams directData pair1813 2200 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2200
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2200
      37 37 55 55 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2200
        1813 2200 0 0 37 55 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 55 37
        50 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2212 :
    rowColumnCheck integerGrams directData pair1813 2212 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2212
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2212
      37 37 56 56 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2212
        1813 2212 0 0 37 56 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 56 37
        48 2 24 21 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0693 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2223 :
    rowColumnCheck integerGrams directData pair1813 2223 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2223
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2223
      37 37 57 57 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query1813.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2223
        1813 2223 0 0 37 57 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 57 37
        17 1 20 30 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_1813_2233 :
    rowColumnCheck integerGrams directData pair1813 2233 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2233
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2233
      37 37 58 58 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2233
        1813 2233 0 0 37 58 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 58 37
        25 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2242 :
    rowColumnCheck integerGrams directData pair1813 2242 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2242
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2242
      37 37 59 59 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2242
        1813 2242 0 0 37 59 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 59 37
        153 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2250 :
    rowColumnCheck integerGrams directData pair1813 2250 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2250
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2250
      37 37 60 60 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2250
        1813 2250 0 0 37 60 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 60 37
        145 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2257 :
    rowColumnCheck integerGrams directData pair1813 2257 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2257
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2257
      37 37 61 61 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2257
        1813 2257 0 0 37 61 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 61 37
        21 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2263 :
    rowColumnCheck integerGrams directData pair1813 2263 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2263
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2263
      37 37 62 62 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2263
        1813 2263 0 0 37 62 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 62 37
        85 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2268 :
    rowColumnCheck integerGrams directData pair1813 2268 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2268
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2268
      37 37 63 63 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2268
        1813 2268 0 0 37 63 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 63 37
        81 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2272 :
    rowColumnCheck integerGrams directData pair1813 2272 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2272
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2272
      37 37 64 64 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2272
        1813 2272 0 0 37 64 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 64 37
        19 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1813_2275 :
    rowColumnCheck integerGrams directData pair1813 2275 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2275
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2275
      37 37 65 65 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2275
        1813 2275 0 0 37 65 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 65 37
        51 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
