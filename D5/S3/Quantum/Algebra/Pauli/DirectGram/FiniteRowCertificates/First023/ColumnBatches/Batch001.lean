/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch001.coefficient_1288_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1288_1717 :
    rowColumnCheck integerGrams directData pair1288 1717 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1717
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1717
      23 23 34 34 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1717
        1288 1717 0 0 23 34 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 34 23
        6 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1750 :
    rowColumnCheck integerGrams directData pair1288 1750 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1750
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1750
      23 23 35 35 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1750
        1288 1750 0 0 23 35 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 35 23
        70 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1782 :
    rowColumnCheck integerGrams directData pair1288 1782 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1782
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1782
      23 23 36 36 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1782
        1288 1782 0 0 23 36 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 36 23
        66 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_1813 :
    rowColumnCheck integerGrams directData pair1288 1813 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1813
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1813
      23 23 37 37 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1813
        1288 1813 0 0 23 37 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 37 23
        35 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1578 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_1843 :
    rowColumnCheck integerGrams directData pair1288 1843 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1843
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1843
      23 23 38 38 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1843
        1288 1843 0 0 23 38 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 38 23
        43 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1579 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_1872 :
    rowColumnCheck integerGrams directData pair1288 1872 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1872
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1872
      23 23 39 39 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1872
        1288 1872 0 0 23 39 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 39 23
        171 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1580 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_1900 :
    rowColumnCheck integerGrams directData pair1288 1900 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1900
      23 23 40 40 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1900
        1288 1900 0 0 23 40 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 40 23
        163 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1581 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_1927 :
    rowColumnCheck integerGrams directData pair1288 1927 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1927
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1927
      23 23 41 41 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1927
        1288 1927 0 0 23 41 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 41 23
        39 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1582 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_1953 :
    rowColumnCheck integerGrams directData pair1288 1953 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1953
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1953
      23 23 42 42 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1953
        1288 1953 0 0 23 42 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 42 23
        103 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1583 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_1978 :
    rowColumnCheck integerGrams directData pair1288 1978 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair1978
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair1978
      23 23 43 43 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair1978
        1288 1978 0 0 23 43 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 43 23
        99 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1584 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2002 :
    rowColumnCheck integerGrams directData pair1288 2002 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2002
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2002
      23 23 44 44 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2002
        1288 2002 0 0 23 44 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 44 44 23
        33 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1585 ordered_query2971
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_2025 :
    rowColumnCheck integerGrams directData pair1288 2025 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2025
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2025
      23 23 45 45 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1288.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2025
        1288 2025 0 0 23 45 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 45 23
        1 1 8 18 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1586 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0338 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1288_2047 :
    rowColumnCheck integerGrams directData pair1288 2047 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2047
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2047
      23 23 46 46 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2047
        1288 2047 0 0 23 46 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 46 23
        3 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_2068 :
    rowColumnCheck integerGrams directData pair1288 2068 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2068
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2068
      23 23 47 47 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2068
        1288 2068 0 0 23 47 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 47 23
        51 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_2088 :
    rowColumnCheck integerGrams directData pair1288 2088 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2088
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2088
      23 23 48 48 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2088
        1288 2088 0 0 23 48 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 48 23
        59 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1589 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2107 :
    rowColumnCheck integerGrams directData pair1288 2107 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2107
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2107
      23 23 49 49 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2107
        1288 2107 0 0 23 49 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 49 23
        187 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1590 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2125 :
    rowColumnCheck integerGrams directData pair1288 2125 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2125
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2125
      23 23 50 50 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2125
        1288 2125 0 0 23 50 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 50 23
        179 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1591 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2142 :
    rowColumnCheck integerGrams directData pair1288 2142 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2142
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2142
      23 23 51 51 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2142
        1288 2142 0 0 23 51 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 51 23
        55 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1592 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2158 :
    rowColumnCheck integerGrams directData pair1288 2158 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2158
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2158
      23 23 52 52 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2158
        1288 2158 0 0 23 52 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 52 23
        119 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1593 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2173 :
    rowColumnCheck integerGrams directData pair1288 2173 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2173
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2173
      23 23 53 53 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2173
        1288 2173 0 0 23 53 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 53 53 23
        115 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1594 ordered_query3574
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2187 :
    rowColumnCheck integerGrams directData pair1288 2187 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2187
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2187
      23 23 54 54 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2187
        1288 2187 0 0 23 54 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 54 54 23
        49 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1595 ordered_query3641
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_2200 :
    rowColumnCheck integerGrams directData pair1288 2200 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2200
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2200
      23 23 55 55 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1288.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2200
        1288 2200 0 0 23 55 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 55 23
        17 1 8 18 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0338 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1288_2212 :
    rowColumnCheck integerGrams directData pair1288 2212 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2212
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2212
      23 23 56 56 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2212
        1288 2212 0 0 23 56 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 56 23
        19 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1288_2223 :
    rowColumnCheck integerGrams directData pair1288 2223 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2223
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2223
      23 23 57 57 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query1288.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2223
        1288 2223 0 0 23 57 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 57 23
        50 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_1288_2233 :
    rowColumnCheck integerGrams directData pair1288 2233 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2233
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2233
      23 23 58 58 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2233
        1288 2233 0 0 23 58 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 58 23
        58 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1599 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2242 :
    rowColumnCheck integerGrams directData pair1288 2242 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2242
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2242
      23 23 59 59 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2242
        1288 2242 0 0 23 59 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 59 23
        186 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1600 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2250 :
    rowColumnCheck integerGrams directData pair1288 2250 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2250
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2250
      23 23 60 60 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2250
        1288 2250 0 0 23 60 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 60 23
        178 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1601 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2257 :
    rowColumnCheck integerGrams directData pair1288 2257 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2257
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2257
      23 23 61 61 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2257
        1288 2257 0 0 23 61 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 61 23
        54 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1602 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2263 :
    rowColumnCheck integerGrams directData pair1288 2263 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2263
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2263
      23 23 62 62 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2263
        1288 2263 0 0 23 62 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 62 23
        118 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1603 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2268 :
    rowColumnCheck integerGrams directData pair1288 2268 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2268
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2268
      23 23 63 63 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1288.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2268
        1288 2268 0 0 23 63 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1604 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 63 63 23
        114 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1604 ordered_query4244
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1288_2272 :
    rowColumnCheck integerGrams directData pair1288 2272 = true := by
  apply row_decoded_column integerGrams directData pair1288 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1288 pair2272
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1288 pair2272
      23 23 64 64 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1288.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1288 pair2272
        1288 2272 0 0 23 64 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1288 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1605 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 64 64 23
        48 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1605 ordered_query4311
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
