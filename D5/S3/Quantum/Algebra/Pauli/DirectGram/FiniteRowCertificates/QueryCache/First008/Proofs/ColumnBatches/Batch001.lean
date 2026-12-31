/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch001.coefficient_0508_1683
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_1683 :
    rowColumnCheck integerGrams directData pair0508 1683 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1683
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1683
      8 8 33 33 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1683
        508 1683 0 0 8 33 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 33 8
        228 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1717 :
    rowColumnCheck integerGrams directData pair0508 1717 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1717
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1717
      8 8 34 34 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1717
        508 1717 0 0 8 34 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 34 8
        96 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1750 :
    rowColumnCheck integerGrams directData pair0508 1750 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1750
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1750
      8 8 35 35 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1750
        508 1750 0 0 8 35 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 35 8
        32 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0571 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_1782 :
    rowColumnCheck integerGrams directData pair0508 1782 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1782
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1782
      8 8 36 36 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1782
        508 1782 0 0 8 36 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 36 8
        36 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1813 :
    rowColumnCheck integerGrams directData pair0508 1813 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1813
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1813
      8 8 37 37 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1813
        508 1813 0 0 8 37 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 37 8
        69 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_1843 :
    rowColumnCheck integerGrams directData pair0508 1843 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1843
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1843
      8 8 38 38 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1843
        508 1843 0 0 8 38 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 38 8
        77 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1872 :
    rowColumnCheck integerGrams directData pair0508 1872 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1872
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1872
      8 8 39 39 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1872
        508 1872 0 0 8 39 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 39 8
        205 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1900 :
    rowColumnCheck integerGrams directData pair0508 1900 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1900
      8 8 40 40 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1900
        508 1900 0 0 8 40 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 40 8
        197 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1927 :
    rowColumnCheck integerGrams directData pair0508 1927 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1927
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1927
      8 8 41 41 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1927
        508 1927 0 0 8 41 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 41 8
        65 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1953 :
    rowColumnCheck integerGrams directData pair0508 1953 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1953
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1953
      8 8 42 42 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1953
        508 1953 0 0 8 42 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 42 8
        1 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0578 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_1978 :
    rowColumnCheck integerGrams directData pair0508 1978 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1978
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1978
      8 8 43 43 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1978
        508 1978 0 0 8 43 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 43 8
        5 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2002 :
    rowColumnCheck integerGrams directData pair0508 2002 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2002
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2002
      8 8 44 44 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2002
        508 2002 0 0 8 44 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 44 8
        71 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2025 :
    rowColumnCheck integerGrams directData pair0508 2025 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2025
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2025
      8 8 45 45 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2025
        508 2025 0 0 8 45 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 45 8
        103 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0581 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2047 :
    rowColumnCheck integerGrams directData pair0508 2047 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2047
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2047
      8 8 46 46 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2047
        508 2047 0 0 8 46 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 46 8
        101 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0582 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2068 :
    rowColumnCheck integerGrams directData pair0508 2068 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2068
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2068
      8 8 47 47 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2068
        508 2068 0 0 8 47 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 47 8
        85 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0583 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_2088 :
    rowColumnCheck integerGrams directData pair0508 2088 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2088
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2088
      8 8 48 48 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2088
        508 2088 0 0 8 48 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 48 8
        93 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2107 :
    rowColumnCheck integerGrams directData pair0508 2107 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2107
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2107
      8 8 49 49 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2107
        508 2107 0 0 8 49 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 49 8
        221 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2125 :
    rowColumnCheck integerGrams directData pair0508 2125 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2125
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2125
      8 8 50 50 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2125
        508 2125 0 0 8 50 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 50 8
        213 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2142 :
    rowColumnCheck integerGrams directData pair0508 2142 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2142
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2142
      8 8 51 51 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2142
        508 2142 0 0 8 51 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 51 8
        81 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2158 :
    rowColumnCheck integerGrams directData pair0508 2158 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2158
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2158
      8 8 52 52 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2158
        508 2158 0 0 8 52 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 52 8
        17 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_2173 :
    rowColumnCheck integerGrams directData pair0508 2173 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2173
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2173
      8 8 53 53 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2173
        508 2173 0 0 8 53 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 53 8
        21 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2187 :
    rowColumnCheck integerGrams directData pair0508 2187 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2187
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2187
      8 8 54 54 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2187
        508 2187 0 0 8 54 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 54 8
        87 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2200 :
    rowColumnCheck integerGrams directData pair0508 2200 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2200
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2200
      8 8 55 55 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2200
        508 2200 0 0 8 55 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 55 8
        119 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0591 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2212 :
    rowColumnCheck integerGrams directData pair0508 2212 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2212
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2212
      8 8 56 56 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2212
        508 2212 0 0 8 56 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 56 8
        117 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0592 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2223 :
    rowColumnCheck integerGrams directData pair0508 2223 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2223
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2223
      8 8 57 57 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2223
        508 2223 0 0 8 57 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 57 8
        84 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0593 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_2233 :
    rowColumnCheck integerGrams directData pair0508 2233 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2233
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2233
      8 8 58 58 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2233
        508 2233 0 0 8 58 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 58 8
        92 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0594 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2242 :
    rowColumnCheck integerGrams directData pair0508 2242 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2242
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2242
      8 8 59 59 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2242
        508 2242 0 0 8 59 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 59 8
        220 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0595 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2250 :
    rowColumnCheck integerGrams directData pair0508 2250 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2250
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2250
      8 8 60 60 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2250
        508 2250 0 0 8 60 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 60 8
        212 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0596 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2257 :
    rowColumnCheck integerGrams directData pair0508 2257 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2257
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2257
      8 8 61 61 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2257
        508 2257 0 0 8 61 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 61 8
        80 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2263 :
    rowColumnCheck integerGrams directData pair0508 2263 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2263
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2263
      8 8 62 62 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2263
        508 2263 0 0 8 62 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 62 8
        16 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0598 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_2268 :
    rowColumnCheck integerGrams directData pair0508 2268 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2268
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2268
      8 8 63 63 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2268
        508 2268 0 0 8 63 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 63 8
        20 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2272 :
    rowColumnCheck integerGrams directData pair0508 2272 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2272
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2272
      8 8 64 64 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2272
        508 2272 0 0 8 64 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 64 8
        86 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0600 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
