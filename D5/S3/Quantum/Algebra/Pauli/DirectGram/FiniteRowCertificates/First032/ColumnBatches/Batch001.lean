/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First032/ColumnBatches/Batch001.coefficient_1648_1717
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1648_1717 :
    rowColumnCheck integerGrams directData pair1648 1717 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1717
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1717
      32 32 34 34 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1717
        1648 1717 0 0 32 34 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 34 32
        140 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2178 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_1750 :
    rowColumnCheck integerGrams directData pair1648 1750 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1750
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1750
      32 32 35 35 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1750
        1648 1750 0 0 32 35 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 35 32
        204 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2179 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_1782 :
    rowColumnCheck integerGrams directData pair1648 1782 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1782
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1782
      32 32 36 36 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1782
        1648 1782 0 0 32 36 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 36 32
        200 2 4 13 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2180 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0125 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_1813 :
    rowColumnCheck integerGrams directData pair1648 1813 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1813
      32 32 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1648.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1813
        1648 1813 0 0 32 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 37 37 32
        169 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2181 ordered_query2511
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1648_1843 :
    rowColumnCheck integerGrams directData pair1648 1843 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1843
      32 32 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1843
        1648 1843 0 0 32 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 38 38 32
        161 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2182 ordered_query2578
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_1872 :
    rowColumnCheck integerGrams directData pair1648 1872 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1872
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1872
      32 32 39 39 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1872
        1648 1872 0 0 32 39 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 39 39 32
        33 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2183 ordered_query2645
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_1900 :
    rowColumnCheck integerGrams directData pair1648 1900 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1900
      32 32 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1900
        1648 1900 0 0 32 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 40 40 32
        41 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2184 ordered_query2712
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_1927 :
    rowColumnCheck integerGrams directData pair1648 1927 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1927
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1927
      32 32 41 41 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1927
        1648 1927 0 0 32 41 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 41 41 32
        173 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2185 ordered_query2779
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_1953 :
    rowColumnCheck integerGrams directData pair1648 1953 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1953
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1953
      32 32 42 42 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1953
        1648 1953 0 0 32 42 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 42 42 32
        237 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2186 ordered_query2846
        mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_1978 :
    rowColumnCheck integerGrams directData pair1648 1978 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair1978
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair1978
      32 32 43 43 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair1978
        1648 1978 0 0 32 43 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 43 43 32
        233 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2187 ordered_query2913
        mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_2002 :
    rowColumnCheck integerGrams directData pair1648 2002 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2002
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2002
      32 32 44 44 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2002
        1648 2002 0 0 32 44 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 44 44 32
        171 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2188 ordered_query2980
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2025 :
    rowColumnCheck integerGrams directData pair1648 2025 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2025
      32 32 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2025
        1648 2025 0 0 32 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 45 45 32
        139 3 6 12 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2189 ordered_query3047
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2047 :
    rowColumnCheck integerGrams directData pair1648 2047 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2047
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2047
      32 32 46 46 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2047
        1648 2047 0 0 32 46 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 46 46 32
        137 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2190 ordered_query3114
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_2068 :
    rowColumnCheck integerGrams directData pair1648 2068 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2068
      32 32 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1648.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2068
        1648 2068 0 0 32 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 47 47 32
        185 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2191 ordered_query3181
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1648_2088 :
    rowColumnCheck integerGrams directData pair1648 2088 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2088
      32 32 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2088
        1648 2088 0 0 32 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 48 48 32
        177 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2192 ordered_query3248
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2107 :
    rowColumnCheck integerGrams directData pair1648 2107 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2107
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2107
      32 32 49 49 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2107
        1648 2107 0 0 32 49 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 49 49 32
        49 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2193 ordered_query3315
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_2125 :
    rowColumnCheck integerGrams directData pair1648 2125 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2125
      32 32 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2125
        1648 2125 0 0 32 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 50 50 32
        57 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2194 ordered_query3382
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2142 :
    rowColumnCheck integerGrams directData pair1648 2142 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2142
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2142
      32 32 51 51 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2142
        1648 2142 0 0 32 51 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 51 51 32
        189 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2195 ordered_query3449
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_2158 :
    rowColumnCheck integerGrams directData pair1648 2158 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2158
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2158
      32 32 52 52 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2158
        1648 2158 0 0 32 52 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 52 52 32
        253 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2196 ordered_query3516
        mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_2173 :
    rowColumnCheck integerGrams directData pair1648 2173 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2173
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2173
      32 32 53 53 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2173
        1648 2173 0 0 32 53 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 53 53 32
        249 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2197 ordered_query3583
        mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_2187 :
    rowColumnCheck integerGrams directData pair1648 2187 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2187
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2187
      32 32 54 54 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2187
        1648 2187 0 0 32 54 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 54 54 32
        187 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2198 ordered_query3650
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2200 :
    rowColumnCheck integerGrams directData pair1648 2200 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2200
      32 32 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2200
        1648 2200 0 0 32 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 55 55 32
        155 3 6 12 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2199 ordered_query3717
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2212 :
    rowColumnCheck integerGrams directData pair1648 2212 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2212
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2212
      32 32 56 56 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2212
        1648 2212 0 0 32 56 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 56 56 32
        153 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2200 ordered_query3784
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_2223 :
    rowColumnCheck integerGrams directData pair1648 2223 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2223
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2223
      32 32 57 57 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1648.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2223
        1648 2223 0 0 32 57 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 57 57 32
        184 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2201 ordered_query3851
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1648_2233 :
    rowColumnCheck integerGrams directData pair1648 2233 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2233
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2233
      32 32 58 58 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2233
        1648 2233 0 0 32 58 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 58 58 32
        176 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2202 ordered_query3918
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2242 :
    rowColumnCheck integerGrams directData pair1648 2242 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2242
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2242
      32 32 59 59 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1648.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2242
        1648 2242 0 0 32 59 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 59 59 32
        48 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2203 ordered_query3985
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1648_2250 :
    rowColumnCheck integerGrams directData pair1648 2250 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2250
      32 32 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2250
        1648 2250 0 0 32 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 60 60 32
        56 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2204 ordered_query4052
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1648_2257 :
    rowColumnCheck integerGrams directData pair1648 2257 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2257
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2257
      32 32 61 61 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2257
        1648 2257 0 0 32 61 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 61 61 32
        188 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2205 ordered_query4119
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_2263 :
    rowColumnCheck integerGrams directData pair1648 2263 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2263
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2263
      32 32 62 62 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2263
        1648 2263 0 0 32 62 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 62 62 32
        252 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2206 ordered_query4186
        First066Data.first066_mixed_map252 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_2268 :
    rowColumnCheck integerGrams directData pair1648 2268 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2268
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2268
      32 32 63 63 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1648.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2268
        1648 2268 0 0 32 63 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 63 63 32
        248 4 1 4 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2207 ordered_query4253
        First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0010 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1648_2272 :
    rowColumnCheck integerGrams directData pair1648 2272 = true := by
  apply row_decoded_column integerGrams directData pair1648 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1648 pair2272
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1648 pair2272
      32 32 64 64 234991000459037721666828060
      23630461384664711678333171940
      pair_query1648.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1648 pair2272
        1648 2272 0 0 32 64 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1648 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 64 64 32
        186 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2208 ordered_query4320
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
