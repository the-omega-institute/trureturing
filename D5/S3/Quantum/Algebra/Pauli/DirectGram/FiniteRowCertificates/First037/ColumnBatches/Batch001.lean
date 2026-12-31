/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch001.coefficient_1829_1938
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1829_1938 :
    rowColumnCheck integerGrams directData pair1829 1938 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1938
    1938 pair_query1938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1938
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1938
      37 53 41 52 0
      0 0 0 0
      pair_query1829.permutations pair_query1938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1938
        1829 1938 80 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1938
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 52 53
        4 1 7 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 41 53
        84 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 52 37
        84 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 41 37
        4 1 38 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_1962 :
    rowColumnCheck integerGrams directData pair1829 1962 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1962
    1962 pair_query1962.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1962
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1962
      37 53 42 51 0
      0 0 0 0
      pair_query1829.permutations pair_query1962.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1962
        1829 1962 80 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1962
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 51 53
        68 1 7 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 42 53
        20 2 24 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 51 37
        20 2 23 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3593 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 42 37
        68 1 38 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1829_1982 :
    rowColumnCheck integerGrams directData pair1829 1982 = true := by
  apply row_decoded_column integerGrams directData pair1829 pair1982
    1982 pair_query1982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1829 pair1982
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1829 pair1982
      37 53 43 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1829.permutations pair_query1982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1829 pair1982
        1829 1982 80 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1829 pair_query1982
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 47 53
        64 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 43 53
        16 1 30 36 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 47 37
        16 1 26 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3594 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 43 37
        64 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1830_0064 :
    rowColumnCheck integerGrams directData pair1830 64 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair0064
    64 pair_query0064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair0064
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair0064
      37 54 0 64 0
      0 0 0 0
      pair_query1830.permutations pair_query0064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair0064
        1830 64 18 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query0064
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 64 54
        1 1 10 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 0 54
        19 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 64 37
        19 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 0 37
        1 1 27 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_0993 :
    rowColumnCheck integerGrams directData pair1830 993 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair0993
    993 pair_query0993.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair0993
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair0993
      37 54 16 57 0
      0 0 0 0
      pair_query1830.permutations pair_query0993.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair0993
        1830 993 18 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query0993
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 57 54
        3 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 16 54
        17 1 20 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 57 37
        17 1 17 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 16 37
        3 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1044 :
    rowColumnCheck integerGrams directData pair1830 1044 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1044
    1044 pair_query1044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1044
      37 54 17 58 0
      0 0 0 0
      pair_query1830.permutations pair_query1044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1044
        1830 1044 18 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1044
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 58 54
        11 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 17 54
        25 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 58 37
        25 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 17 37
        11 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3676 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1094 :
    rowColumnCheck integerGrams directData pair1830 1094 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1094
    1094 pair_query1094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1094
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1094
      37 54 18 59 0
      0 0 0 0
      pair_query1830.permutations pair_query1094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1094
        1830 1094 18 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1094
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 59 54
        139 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 18 54
        153 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 59 37
        153 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 18 37
        139 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1143 :
    rowColumnCheck integerGrams directData pair1830 1143 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1143
    1143 pair_query1143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1143
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1143
      37 54 19 60 0
      0 0 0 0
      pair_query1830.permutations pair_query1143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1143
        1830 1143 18 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1143
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 60 54
        131 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 19 54
        145 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 60 37
        145 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 19 37
        131 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3678 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1191 :
    rowColumnCheck integerGrams directData pair1830 1191 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1191
    1191 pair_query1191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1191
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1191
      37 54 20 61 0
      0 0 0 0
      pair_query1830.permutations pair_query1191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1191
        1830 1191 18 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1191
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 61 54
        7 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 20 54
        21 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 61 37
        21 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 20 37
        7 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3679 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1238 :
    rowColumnCheck integerGrams directData pair1830 1238 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1238
    1238 pair_query1238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1238
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1238
      37 54 21 62 0
      0 0 0 0
      pair_query1830.permutations pair_query1238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1238
        1830 1238 18 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1238
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 62 54
        71 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 21 54
        85 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 62 37
        85 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3639 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 21 37
        71 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3680 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1284 :
    rowColumnCheck integerGrams directData pair1830 1284 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1284
    1284 pair_query1284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1284
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1284
      37 54 22 63 0
      0 0 0 0
      pair_query1830.permutations pair_query1284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1284
        1830 1284 18 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1284
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 63 54
        67 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 22 54
        81 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 63 37
        81 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 22 37
        67 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_1331 :
    rowColumnCheck integerGrams directData pair1830 1331 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1331
    1331 pair_query1331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1331
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1331
      37 54 23 66 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1830.permutations pair_query1331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1331
        1830 1331 18 2 11 8 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1331
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 66 54
        35 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 23 54
        49 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 66 37
        49 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 23 37
        35 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1830_1610 :
    rowColumnCheck integerGrams directData pair1830 1610 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1610
    1610 pair_query1610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1610
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1610
      37 54 30 65 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1830.permutations pair_query1610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1610
        1830 1610 18 2 11 9 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1610
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 65 54
        33 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2509 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 30 54
        51 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2544 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 65 37
        51 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3648 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 30 37
        33 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3683 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1830_1830 :
    rowColumnCheck integerGrams directData pair1830 1830 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair1830
    1830 pair_query1830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair1830
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair1830
      37 54 37 54 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1830.permutations pair_query1830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair1830
        1830 1830 18 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query1830
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 54 54
        0 0 37 54 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 37 54
        18 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 54 37
        18 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 37 37
        0 0 54 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3655 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1830_2005 :
    rowColumnCheck integerGrams directData pair1830 2005 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair2005
    2005 pair_query2005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair2005
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair2005
      37 54 44 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1830.permutations pair_query2005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair2005
        1830 2005 18 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query2005
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 47 54
        2 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 44 54
        16 1 30 37 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 47 37
        16 1 27 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 44 37
        2 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1830_2036 :
    rowColumnCheck integerGrams directData pair1830 2036 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair2036
    2036 pair_query2036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair2036
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair2036
      37 54 45 56 0
      0 0 0 0
      pair_query1830.permutations pair_query2036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair2036
        1830 2036 18 2 11 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query2036
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 56 54
        34 1 7 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 45 54
        48 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 56 37
        48 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 45 37
        34 1 28 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1830_2056 :
    rowColumnCheck integerGrams directData pair1830 2056 = true := by
  apply row_decoded_column integerGrams directData pair1830 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1830 pair2056
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1830 pair2056
      37 54 46 55 0
      0 0 0 0
      pair_query1830.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1830 pair2056
        1830 2056 18 2 11 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1830 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 55 54
        32 1 7 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 46 54
        50 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 55 37
        50 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 46 37
        32 1 38 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_0065 :
    rowColumnCheck integerGrams directData pair1831 65 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair0065
    65 pair_query0065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair0065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair0065
      37 55 0 65 0
      0 0 0 0
      pair_query1831.permutations pair_query0065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair0065
        1831 65 50 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query0065
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 65 55
        1 1 10 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 0 55
        51 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 65 37
        51 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3685 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 0 37
        1 1 28 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1002 :
    rowColumnCheck integerGrams directData pair1831 1002 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1002
    1002 pair_query1002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1002
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1002
      37 55 16 66 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1831.permutations pair_query1002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1002
        1831 1002 50 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1002
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 66 55
        3 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2495 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 16 55
        49 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2545 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 66 37
        49 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3701 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 16 37
        3 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3751 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1831_1322 :
    rowColumnCheck integerGrams directData pair1831 1322 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1322
    1322 pair_query1322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1322
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1322
      37 55 23 57 0
      0 0 0 0
      pair_query1831.permutations pair_query1322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1322
        1831 1322 50 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1322
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 57 55
        35 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 23 55
        17 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 57 37
        17 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 23 37
        35 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1366 :
    rowColumnCheck integerGrams directData pair1831 1366 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1366
    1366 pair_query1366.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1366
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1366
      37 55 24 58 0
      0 0 0 0
      pair_query1831.permutations pair_query1366.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1366
        1831 1366 50 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1366
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 58 55
        43 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query3941
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 24 55
        25 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 58 37
        25 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 58 24 37
        43 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3743 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1409 :
    rowColumnCheck integerGrams directData pair1831 1409 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1409
    1409 pair_query1409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1409
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1409
      37 55 25 59 0
      0 0 0 0
      pair_query1831.permutations pair_query1409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1409
        1831 1409 50 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1409
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 59 55
        171 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query4008
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 25 55
        153 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 59 37
        153 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 59 25 37
        171 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3744 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1451 :
    rowColumnCheck integerGrams directData pair1831 1451 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1451
    1451 pair_query1451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1451
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1451
      37 55 26 60 0
      0 0 0 0
      pair_query1831.permutations pair_query1451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1451
        1831 1451 50 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1451
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 60 55
        163 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query4075
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 26 55
        145 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 60 37
        145 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 60 26 37
        163 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3745 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1492 :
    rowColumnCheck integerGrams directData pair1831 1492 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1492
    1492 pair_query1492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1492
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1492
      37 55 27 61 0
      0 0 0 0
      pair_query1831.permutations pair_query1492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1492
        1831 1492 50 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1492
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 61 55
        39 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2506 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 27 55
        21 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 61 37
        21 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 27 37
        39 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1831_1532 :
    rowColumnCheck integerGrams directData pair1831 1532 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1532
    1532 pair_query1532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1532
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1532
      37 55 28 62 0
      0 0 0 0
      pair_query1831.permutations pair_query1532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1532
        1831 1532 50 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1532
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 62 55
        103 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query4209
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 28 55
        85 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 62 37
        85 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 62 28 37
        103 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3747 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1571 :
    rowColumnCheck integerGrams directData pair1831 1571 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1571
    1571 pair_query1571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1571
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1571
      37 55 29 63 0
      0 0 0 0
      pair_query1831.permutations pair_query1571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1571
        1831 1571 50 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1571
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 63 55
        99 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query4276
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 29 55
        81 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 63 37
        81 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 63 29 37
        99 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3748 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_1609 :
    rowColumnCheck integerGrams directData pair1831 1609 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1609
    1609 pair_query1609.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1609
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1609
      37 55 30 64 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1831.permutations pair_query1609.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1609
        1831 1609 50 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1609
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 64 55
        33 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 30 55
        19 2 20 9 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 64 37
        19 2 18 25 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 30 37
        33 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1831_1831 :
    rowColumnCheck integerGrams directData pair1831 1831 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair1831
    1831 pair_query1831.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair1831
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair1831
      37 55 37 55 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1831.permutations pair_query1831.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair1831
        1831 1831 50 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query1831
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 55 55
        0 0 37 55 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 37 55
        50 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 55 37
        50 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 37 37
        0 0 55 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3722 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1831_2014 :
    rowColumnCheck integerGrams directData pair1831 2014 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair2014
    2014 pair_query2014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair2014
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair2014
      37 55 44 56 0
      0 0 0 0
      pair_query1831.permutations pair_query2014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair2014
        1831 2014 50 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query2014
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 56 55
        2 1 7 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 44 55
        48 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 56 37
        48 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3729 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 44 37
        2 1 28 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1831_2027 :
    rowColumnCheck integerGrams directData pair1831 2027 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair2027
    2027 pair_query2027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair2027
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair2027
      37 55 45 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1831.permutations pair_query2027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair2027
        1831 2027 50 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query2027
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 47 55
        34 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 45 55
        16 1 30 38 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 47 37
        16 1 28 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3730 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 45 37
        34 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1831_2055 :
    rowColumnCheck integerGrams directData pair1831 2055 = true := by
  apply row_decoded_column integerGrams directData pair1831 pair2055
    2055 pair_query2055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1831 pair2055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1831 pair2055
      37 55 46 54 0
      0 0 0 0
      pair_query1831.permutations pair_query2055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1831 pair2055
        1831 2055 50 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1831 pair_query2055
        holo_map050 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 54 55
        32 1 7 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 46 55
        18 2 24 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 54 37
        18 2 22 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 46 37
        32 1 28 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_0066 :
    rowColumnCheck integerGrams directData pair1832 66 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair0066
    66 pair_query0066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair0066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair0066
      37 56 0 66 0
      0 0 0 0
      pair_query1832.permutations pair_query0066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair0066
        1832 66 48 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query0066
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 66 56
        1 1 10 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 0 56
        49 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 66 37
        49 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3752 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 0 37
        1 1 29 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_1001 :
    rowColumnCheck integerGrams directData pair1832 1001 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1001
    1001 pair_query1001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1001
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1001
      37 56 16 65 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1832.permutations pair_query1001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1001
        1832 1001 48 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1001
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 65 56
        3 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 16 56
        51 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 65 37
        51 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3768 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 16 37
        3 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1832_1329 :
    rowColumnCheck integerGrams directData pair1832 1329 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1329
    1329 pair_query1329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1329
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1329
      37 56 23 64 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1832.permutations pair_query1329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1329
        1832 1329 48 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1329
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 64 56
        35 2 10 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2502 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 23 56
        19 2 20 8 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2543 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 64 37
        19 2 19 25 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3775 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 23 37
        35 2 23 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3816 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1832_1602 :
    rowColumnCheck integerGrams directData pair1832 1602 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1602
    1602 pair_query1602.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1602
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1602
      37 56 30 57 0
      0 0 0 0
      pair_query1832.permutations pair_query1602.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1602
        1832 1602 48 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1602
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 57 56
        33 2 10 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 30 56
        17 1 20 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 57 37
        17 1 19 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3782 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 30 37
        33 2 21 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_1639 :
    rowColumnCheck integerGrams directData pair1832 1639 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1639
    1639 pair_query1639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1639
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1639
      37 56 31 58 0
      0 0 0 0
      pair_query1832.permutations pair_query1639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1639
        1832 1639 48 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1639
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 58 56
        41 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2510 ordered_query3942
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 31 56
        25 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query2133
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 31 58 37
        25 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3783 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 58 31 37
        41 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3810 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1832_1675 :
    rowColumnCheck integerGrams directData pair1832 1675 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1675
    1675 pair_query1675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1675
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1675
      37 56 32 59 0
      0 0 0 0
      pair_query1832.permutations pair_query1675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1675
        1832 1675 48 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1675
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 59 56
        169 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query4009
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 32 56
        153 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 59 37
        153 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3784 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 59 32 37
        169 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3811 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_1710 :
    rowColumnCheck integerGrams directData pair1832 1710 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1710
    1710 pair_query1710.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1710
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1710
      37 56 33 60 0
      0 0 0 0
      pair_query1832.permutations pair_query1710.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1710
        1832 1710 48 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1710
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 60 56
        161 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2512 ordered_query4076
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 33 56
        145 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 60 37
        145 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3785 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 60 33 37
        161 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3812 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_1744 :
    rowColumnCheck integerGrams directData pair1832 1744 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1744
    1744 pair_query1744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1744
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1744
      37 56 34 61 0
      0 0 0 0
      pair_query1832.permutations pair_query1744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1744
        1832 1744 48 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1744
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 61 56
        37 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2513 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 34 56
        21 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 61 37
        21 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3786 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 34 37
        37 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3813 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_1777 :
    rowColumnCheck integerGrams directData pair1832 1777 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1777
    1777 pair_query1777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1777
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1777
      37 56 35 62 0
      0 0 0 0
      pair_query1832.permutations pair_query1777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1777
        1832 1777 48 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1777
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 62 56
        101 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2514 ordered_query4210
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 35 56
        85 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 62 37
        85 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3787 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 62 35 37
        101 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3814 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_1809 :
    rowColumnCheck integerGrams directData pair1832 1809 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1809
    1809 pair_query1809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1809
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1809
      37 56 36 63 0
      0 0 0 0
      pair_query1832.permutations pair_query1809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1809
        1832 1809 48 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1809
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 63 56
        97 3 7 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2515 ordered_query4277
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 36 56
        81 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 63 37
        81 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3788 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 63 36 37
        97 3 15 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3815 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_1832 :
    rowColumnCheck integerGrams directData pair1832 1832 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair1832
    1832 pair_query1832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair1832
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair1832
      37 56 37 56 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1832.permutations pair_query1832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair1832
        1832 1832 48 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query1832
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 56 56
        0 0 37 56 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 37 56
        48 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2535
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 37 56 37
        48 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3789 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 37 37
        0 0 56 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3808 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3789 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1832_2013 :
    rowColumnCheck integerGrams directData pair1832 2013 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair2013
    2013 pair_query2013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair2013
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair2013
      37 56 44 55 0
      0 0 0 0
      pair_query1832.permutations pair_query2013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair2013
        1832 2013 48 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query2013
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 55 56
        2 1 7 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 44 56
        50 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 55 37
        50 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3796 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 44 37
        2 1 38 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_2034 :
    rowColumnCheck integerGrams directData pair1832 2034 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair2034
    2034 pair_query2034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair2034
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair2034
      37 56 45 54 0
      0 0 0 0
      pair_query1832.permutations pair_query2034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair2034
        1832 2034 48 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query2034
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 54 56
        34 1 7 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 45 56
        18 2 24 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 54 37
        18 2 23 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3797 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 45 37
        34 1 38 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1537 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1832_2048 :
    rowColumnCheck integerGrams directData pair1832 2048 = true := by
  apply row_decoded_column integerGrams directData pair1832 pair2048
    2048 pair_query2048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1832 pair2048
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1832 pair2048
      37 56 46 47 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1832.permutations pair_query2048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1832 pair2048
        1832 2048 48 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1832 pair_query2048
        holo_map048 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 47 56
        32 1 7 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 46 56
        16 1 30 39 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 47 37
        16 1 29 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 46 37
        32 1 18 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3799 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0737 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1833_0047 :
    rowColumnCheck integerGrams directData pair1833 47 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair0047
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair0047
      37 57 0 47 0
      0 0 0 0
      pair_query1833.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair0047
        1833 47 17 1 10 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 47 57
        1 1 10 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 0 57
        16 1 30 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 47 37
        16 1 10 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 0 37
        1 1 30 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1200 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_0114 :
    rowColumnCheck integerGrams directData pair1833 114 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair0114
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair0114
      37 57 1 48 0
      0 0 0 0
      pair_query1833.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair0114
        1833 114 17 1 10 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 48 57
        9 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 1 57
        24 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 48 37
        24 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 1 37
        9 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_0180 :
    rowColumnCheck integerGrams directData pair1833 180 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair0180
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair0180
      37 57 2 49 0
      0 0 0 0
      pair_query1833.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair0180
        1833 180 17 1 10 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 49 57
        137 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 2 57
        152 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 49 37
        152 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 2 37
        137 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1833_0245 :
    rowColumnCheck integerGrams directData pair1833 245 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair0245
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair0245
      37 57 3 50 0
      0 0 0 0
      pair_query1833.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair0245
        1833 245 17 1 10 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 50 57
        129 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 3 57
        144 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 50 37
        144 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 3 37
        129 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_0309 :
    rowColumnCheck integerGrams directData pair1833 309 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair0309
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair0309
      37 57 4 51 0
      0 0 0 0
      pair_query1833.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair0309
        1833 309 17 1 10 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 51 57
        5 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 4 57
        20 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 51 37
        20 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 4 37
        5 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_0552 :
    rowColumnCheck integerGrams directData pair1833 552 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair0552
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair0552
      37 57 8 52 0
      0 0 0 0
      pair_query1833.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair0552
        1833 552 17 1 10 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 52 57
        69 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 8 57
        84 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 52 37
        84 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 8 37
        69 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_0779 :
    rowColumnCheck integerGrams directData pair1833 779 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair0779
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair0779
      37 57 12 53 0
      0 0 0 0
      pair_query1833.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair0779
        1833 779 17 1 10 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 53 57
        65 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 12 57
        80 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 53 37
        80 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 12 37
        65 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_0990 :
    rowColumnCheck integerGrams directData pair1833 990 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair0990
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair0990
      37 57 16 54 0
      0 0 0 0
      pair_query1833.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair0990
        1833 990 17 1 10 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 54 57
        3 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 16 57
        18 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 54 37
        18 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 16 37
        3 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_1320 :
    rowColumnCheck integerGrams directData pair1833 1320 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1320
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1320
      37 57 23 55 0
      0 0 0 0
      pair_query1833.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1320
        1833 1320 17 1 10 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 55 57
        35 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 23 57
        50 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 55 37
        50 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 23 37
        35 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_1601 :
    rowColumnCheck integerGrams directData pair1833 1601 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1601
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1601
      37 57 30 56 0
      0 0 0 0
      pair_query1833.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1601
        1833 1601 17 1 10 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 56 57
        33 2 10 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 30 57
        48 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 56 37
        48 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 30 37
        33 2 24 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1833_1833 :
    rowColumnCheck integerGrams directData pair1833 1833 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1833
    23865452385123749400000000000 16 4
    (34602567905933968974342489180 + (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1833
      37 57 37 57 34602567905933968974342489180
      38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080
      pair_query1833.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1833
        1833 1833 17 1 10 10 20
        (-1) (-1) 34602567905933968974342489180 34602567905933968974342489180
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 57 57
        0 0 37 57 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 37 57
        17 1 20 20 40
        (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 57 37
        17 1 30 30 40
        (-1) (-1) 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 37 37
        0 0 57 37 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3856 (by decide +kernel))
  · exact scalar047_04

theorem coefficient_1833_1863 :
    rowColumnCheck integerGrams directData pair1833 1863 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1863
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1863
      37 57 38 58 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1863
        1833 1863 17 1 10 11 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 58 57
        8 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2517 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 38 57
        25 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2537 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 58 37
        25 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3857 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 38 37
        8 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3877 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1833_1892 :
    rowColumnCheck integerGrams directData pair1833 1892 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1892
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1892
      37 57 39 59 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1892
        1833 1892 17 1 10 12 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 59 57
        136 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2518 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 39 57
        153 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2538 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 59 37
        153 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3858 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 39 37
        136 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3878 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1833_1920 :
    rowColumnCheck integerGrams directData pair1833 1920 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1920
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1920
      37 57 40 60 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1920
        1833 1920 17 1 10 13 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 60 57
        128 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2519 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 40 57
        145 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2539 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 60 37
        145 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3859 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 40 37
        128 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3879 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1833_1947 :
    rowColumnCheck integerGrams directData pair1833 1947 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1947
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1947
      37 57 41 61 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1947
        1833 1947 17 1 10 14 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 61 57
        4 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2520 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 41 57
        21 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2540 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 61 37
        21 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3860 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 41 37
        4 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3880 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1833_1973 :
    rowColumnCheck integerGrams directData pair1833 1973 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1973
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1973
      37 57 42 62 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1973
        1833 1973 17 1 10 15 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 62 57
        68 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2521 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 42 57
        85 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2541 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 62 37
        85 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3861 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 42 37
        68 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3881 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1833_1998 :
    rowColumnCheck integerGrams directData pair1833 1998 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair1998
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair1998
      37 57 43 63 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair1998
        1833 1998 17 1 10 16 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 63 57
        64 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2522 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 43 57
        81 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2542 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 63 37
        81 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3862 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 43 37
        64 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3882 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1833_2022 :
    rowColumnCheck integerGrams directData pair1833 2022 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair2022
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair2022
      37 57 44 64 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair2022
        1833 2022 17 1 10 17 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 64 57
        2 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2523 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 44 57
        19 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2543 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 64 37
        19 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3863 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 44 37
        2 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3883 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1833_2045 :
    rowColumnCheck integerGrams directData pair1833 2045 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair2045
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair2045
      37 57 45 65 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair2045
        1833 2045 17 1 10 18 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 65 57
        34 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2524 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 45 57
        51 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2544 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 65 37
        51 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3864 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 45 37
        34 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3884 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1833_2067 :
    rowColumnCheck integerGrams directData pair1833 2067 = true := by
  apply row_decoded_column integerGrams directData pair1833 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1833 pair2067
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1833 pair2067
      37 57 46 66 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1833.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1833 pair2067
        1833 2067 17 1 10 19 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1833 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 66 57
        32 1 7 19 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2525 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 46 57
        49 2 20 21 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2545 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 66 37
        49 2 24 25 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3865 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 46 37
        32 1 9 17 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3885 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0377 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1834_0048 :
    rowColumnCheck integerGrams directData pair1834 48 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair0048
    48 pair_query0048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair0048
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair0048
      37 58 0 48 0
      0 0 0 0
      pair_query1834.permutations pair_query0048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair0048
        1834 48 25 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query0048
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 48 58
        1 1 10 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 0 58
        24 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query0058
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 0 48 37
        24 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3886 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 0 37
        1 1 31 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1240 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1834_0113 :
    rowColumnCheck integerGrams directData pair1834 113 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair0113
    113 pair_query0113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair0113
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair0113
      37 58 1 47 0
      0 0 0 0
      pair_query1834.permutations pair_query0113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair0113
        1834 113 25 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query0113
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 47 58
        9 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query3207
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 1 58
        16 1 30 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 47 37
        16 1 11 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 47 1 37
        9 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3933 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1834_0181 :
    rowColumnCheck integerGrams directData pair1834 181 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair0181
    181 pair_query0181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair0181
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair0181
      37 58 2 50 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1834.permutations pair_query0181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair0181
        1834 181 25 2 10 8 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query0181
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 50 58
        137 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2481 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 2 58
        144 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2529 ordered_query0192
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 2 50 37
        144 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3888 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 2 37
        137 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3936 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1834_0244 :
    rowColumnCheck integerGrams directData pair1834 244 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair0244
    244 pair_query0244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair0244
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair0244
      37 58 3 49 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1834.permutations pair_query0244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair0244
        1834 244 25 2 10 9 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query0244
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 49 58
        129 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query3341
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 3 58
        152 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 49 37
        152 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 49 3 37
        129 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3935 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1834_0371 :
    rowColumnCheck integerGrams directData pair1834 371 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair0371
    371 pair_query0371.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair0371
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair0371
      37 58 5 51 0
      0 0 0 0
      pair_query1834.permutations pair_query0371.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair0371
        1834 371 25 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query0371
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 5 51 58
        13 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2484 ordered_query3475
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 5 58
        20 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 51 37
        20 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3891 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 51 5 37
        13 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3937 ordered_query0372
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1834_0610 :
    rowColumnCheck integerGrams directData pair1834 610 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair0610
    610 pair_query0610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair0610
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair0610
      37 58 9 52 0
      0 0 0 0
      pair_query1834.permutations pair_query0610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair0610
        1834 610 25 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query0610
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 9 52 58
        77 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2488 ordered_query3542
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 9 58
        84 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query0661
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 9 52 37
        84 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3895 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 52 9 37
        77 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3938 ordered_query0640
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1834_0833 :
    rowColumnCheck integerGrams directData pair1834 833 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair0833
    833 pair_query0833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair0833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair0833
      37 58 13 53 0
      0 0 0 0
      pair_query1834.permutations pair_query0833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair0833
        1834 833 25 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query0833
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 13 53 58
        73 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2492 ordered_query3609
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 13 58
        80 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query0929
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 13 53 37
        80 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3899 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 53 13 37
        73 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3939 ordered_query0908
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1834_1040 :
    rowColumnCheck integerGrams directData pair1834 1040 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair1040
    1040 pair_query1040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair1040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair1040
      37 58 17 54 0
      0 0 0 0
      pair_query1834.permutations pair_query1040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair1040
        1834 1040 25 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query1040
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 54 58
        11 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 17 58
        18 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 54 37
        18 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 17 37
        11 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3940 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1834_1363 :
    rowColumnCheck integerGrams directData pair1834 1363 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair1363
    1363 pair_query1363.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair1363
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair1363
      37 58 24 55 0
      0 0 0 0
      pair_query1834.permutations pair_query1363.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair1363
        1834 1363 25 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query1363
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 55 58
        43 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query3743
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 24 58
        50 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 55 37
        50 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 55 24 37
        43 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3941 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1834_1637 :
    rowColumnCheck integerGrams directData pair1834 1637 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair1637
    1637 pair_query1637.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair1637
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair1637
      37 58 31 56 0
      0 0 0 0
      pair_query1834.permutations pair_query1637.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair1637
        1834 1637 25 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query1637
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 56 58
        41 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2510 ordered_query3810
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 31 58
        48 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 56 37
        48 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 56 31 37
        41 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3942 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1834_1834 :
    rowColumnCheck integerGrams directData pair1834 1834 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair1834
    1834 pair_query1834.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair1834
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair1834
      37 58 37 58 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1834.permutations pair_query1834.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair1834
        1834 1834 25 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query1834
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 58 58
        0 0 37 58 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 37 58
        25 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 58 37
        25 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 37 37
        0 0 58 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3944 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3923 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1834_1862 :
    rowColumnCheck integerGrams directData pair1834 1862 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair1862
    1862 pair_query1862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair1862
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair1862
      37 58 38 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1834.permutations pair_query1862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair1862
        1834 1862 25 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query1862
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 57 58
        8 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 38 58
        17 1 20 21 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 57 37
        17 1 31 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3924 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 38 37
        8 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1834_1893 :
    rowColumnCheck integerGrams directData pair1834 1893 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair1893
    1893 pair_query1893.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair1893
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair1893
      37 58 39 60 0
      0 0 0 0
      pair_query1834.permutations pair_query1893.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair1893
        1834 1893 25 2 10 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query1893
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 60 58
        136 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 39 58
        145 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 60 37
        145 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3925 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 39 37
        136 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1834_1919 :
    rowColumnCheck integerGrams directData pair1834 1919 = true := by
  apply row_decoded_column integerGrams directData pair1834 pair1919
    1919 pair_query1919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1834 pair1919
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1834 pair1919
      37 58 40 59 0
      0 0 0 0
      pair_query1834.permutations pair_query1919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1834 pair1919
        1834 1919 25 2 10 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1834 pair_query1919
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 59 58
        128 1 7 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 40 58
        153 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 59 37
        153 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 40 37
        128 1 39 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_0049 :
    rowColumnCheck integerGrams directData pair1835 49 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair0049
    49 pair_query0049.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair0049
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair0049
      37 59 0 49 0
      0 0 0 0
      pair_query1835.permutations pair_query0049.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair0049
        1835 49 153 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query0049
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 49 59
        1 1 10 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 0 59
        152 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 49 37
        152 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3953 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 0 37
        1 1 32 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1280 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_0116 :
    rowColumnCheck integerGrams directData pair1835 116 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair0116
    116 pair_query0116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair0116
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair0116
      37 59 1 50 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1835.permutations pair_query0116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair0116
        1835 116 153 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query0116
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 50 59
        9 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 1 59
        144 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 50 37
        144 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 1 37
        9 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1835_0178 :
    rowColumnCheck integerGrams directData pair1835 178 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair0178
    178 pair_query0178.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair0178
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair0178
      37 59 2 47 0
      0 0 0 0
      pair_query1835.permutations pair_query0178.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair0178
        1835 178 153 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query0178
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 47 59
        137 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 2 59
        16 1 30 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 47 37
        16 1 12 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 2 37
        137 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_0243 :
    rowColumnCheck integerGrams directData pair1835 243 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair0243
    243 pair_query0243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair0243
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair0243
      37 59 3 48 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1835.permutations pair_query0243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair0243
        1835 243 153 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query0243
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 48 59
        129 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2482 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 3 59
        24 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2527 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 48 37
        24 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3956 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 3 37
        129 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4001 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1835_0432 :
    rowColumnCheck integerGrams directData pair1835 432 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair0432
    432 pair_query0432.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair0432
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair0432
      37 59 6 51 0
      0 0 0 0
      pair_query1835.permutations pair_query0432.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair0432
        1835 432 153 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query0432
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 51 59
        141 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2485 ordered_query3476
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 6 59
        20 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 51 37
        20 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3959 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 51 6 37
        141 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4004 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1835_0667 :
    rowColumnCheck integerGrams directData pair1835 667 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair0667
    667 pair_query0667.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair0667
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair0667
      37 59 10 52 0
      0 0 0 0
      pair_query1835.permutations pair_query0667.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair0667
        1835 667 153 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query0667
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 52 59
        205 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2489 ordered_query3543
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 10 59
        84 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query0729
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 10 52 37
        84 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3963 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 52 10 37
        205 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4005 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_0886 :
    rowColumnCheck integerGrams directData pair1835 886 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair0886
    886 pair_query0886.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair0886
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair0886
      37 59 14 53 0
      0 0 0 0
      pair_query1835.permutations pair_query0886.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair0886
        1835 886 153 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query0886
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 53 59
        201 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2493 ordered_query3610
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 14 59
        80 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 53 37
        80 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3967 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 53 14 37
        201 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4006 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_1089 :
    rowColumnCheck integerGrams directData pair1835 1089 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair1089
    1089 pair_query1089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair1089
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair1089
      37 59 18 54 0
      0 0 0 0
      pair_query1835.permutations pair_query1089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair1089
        1835 1089 153 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query1089
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 54 59
        139 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 18 59
        18 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 54 37
        18 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 18 37
        139 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4007 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_1405 :
    rowColumnCheck integerGrams directData pair1835 1405 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair1405
    1405 pair_query1405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair1405
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair1405
      37 59 25 55 0
      0 0 0 0
      pair_query1835.permutations pair_query1405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair1405
        1835 1405 153 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query1405
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 55 59
        171 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query3744
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 25 59
        50 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 55 37
        50 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3978 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 55 25 37
        171 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4008 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_1672 :
    rowColumnCheck integerGrams directData pair1835 1672 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair1672
    1672 pair_query1672.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair1672
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair1672
      37 59 32 56 0
      0 0 0 0
      pair_query1835.permutations pair_query1672.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair1672
        1835 1672 153 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query1672
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 56 59
        169 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query3811
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 32 59
        48 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 56 37
        48 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 56 32 37
        169 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4009 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_1835 :
    rowColumnCheck integerGrams directData pair1835 1835 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair1835
    1835 pair_query1835.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair1835
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair1835
      37 59 37 59 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1835.permutations pair_query1835.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair1835
        1835 1835 153 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query1835
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 59 59
        0 0 37 59 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 37 59
        153 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 59 37
        153 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 37 37
        0 0 59 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4012 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3990 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1835_1865 :
    rowColumnCheck integerGrams directData pair1835 1865 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair1865
    1865 pair_query1865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair1865
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair1865
      37 59 38 60 0
      0 0 0 0
      pair_query1835.permutations pair_query1865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair1865
        1835 1865 153 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query1865
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 60 59
        8 1 7 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 38 59
        145 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 60 37
        145 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 38 37
        8 1 29 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1835_1890 :
    rowColumnCheck integerGrams directData pair1835 1890 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair1890
    1890 pair_query1890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair1890
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair1890
      37 59 39 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1835.permutations pair_query1890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair1890
        1835 1890 153 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query1890
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 57 59
        136 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 39 59
        17 1 20 22 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 57 37
        17 1 32 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3992 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 39 37
        136 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1835_1918 :
    rowColumnCheck integerGrams directData pair1835 1918 = true := by
  apply row_decoded_column integerGrams directData pair1835 pair1918
    1918 pair_query1918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1835 pair1918
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1835 pair1918
      37 59 40 58 0
      0 0 0 0
      pair_query1835.permutations pair_query1918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1835 pair1918
        1835 1918 153 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1835 pair_query1918
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 58 59
        128 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 40 59
        25 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 58 37
        25 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3993 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 40 37
        128 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_0050 :
    rowColumnCheck integerGrams directData pair1836 50 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair0050
    50 pair_query0050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair0050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair0050
      37 60 0 50 0
      0 0 0 0
      pair_query1836.permutations pair_query0050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair0050
        1836 50 145 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query0050
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 50 60
        1 1 10 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 0 60
        144 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query0060
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 0 50 37
        144 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4020 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 0 37
        1 1 33 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1320 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_0115 :
    rowColumnCheck integerGrams directData pair1836 115 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair0115
    115 pair_query0115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair0115
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair0115
      37 60 1 49 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1836.permutations pair_query0115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair0115
        1836 115 145 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query0115
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 49 60
        9 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2480 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 1 60
        152 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2528 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 49 37
        152 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4021 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 1 37
        9 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4069 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1836_0179 :
    rowColumnCheck integerGrams directData pair1836 179 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair0179
    179 pair_query0179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair0179
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair0179
      37 60 2 48 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1836.permutations pair_query0179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair0179
        1836 179 145 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query0179
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 48 60
        137 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 2 60
        24 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 48 37
        24 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 2 37
        137 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1836_0242 :
    rowColumnCheck integerGrams directData pair1836 242 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair0242
    242 pair_query0242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair0242
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair0242
      37 60 3 47 0
      0 0 0 0
      pair_query1836.permutations pair_query0242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair0242
        1836 242 145 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query0242
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 47 60
        129 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 3 60
        16 1 30 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 47 37
        16 1 13 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 3 37
        129 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_0492 :
    rowColumnCheck integerGrams directData pair1836 492 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair0492
    492 pair_query0492.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair0492
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair0492
      37 60 7 51 0
      0 0 0 0
      pair_query1836.permutations pair_query0492.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair0492
        1836 492 145 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query0492
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 7 51 60
        133 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2486 ordered_query3477
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 7 60
        20 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 51 37
        20 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4027 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 51 7 37
        133 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4071 ordered_query0506
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_0723 :
    rowColumnCheck integerGrams directData pair1836 723 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair0723
    723 pair_query0723.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair0723
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair0723
      37 60 11 52 0
      0 0 0 0
      pair_query1836.permutations pair_query0723.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair0723
        1836 723 145 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query0723
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 11 52 60
        197 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2490 ordered_query3544
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 11 60
        84 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 52 37
        84 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4031 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 52 11 37
        197 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4072 ordered_query0774
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_0938 :
    rowColumnCheck integerGrams directData pair1836 938 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair0938
    938 pair_query0938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair0938
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair0938
      37 60 15 53 0
      0 0 0 0
      pair_query1836.permutations pair_query0938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair0938
        1836 938 145 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query0938
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 15 53 60
        193 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2494 ordered_query3611
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 15 60
        80 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 53 37
        80 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4035 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 53 15 37
        193 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4073 ordered_query1042
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_1137 :
    rowColumnCheck integerGrams directData pair1836 1137 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair1137
    1137 pair_query1137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair1137
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair1137
      37 60 19 54 0
      0 0 0 0
      pair_query1836.permutations pair_query1137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair1137
        1836 1137 145 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query1137
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 54 60
        131 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 19 60
        18 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 54 37
        18 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 19 37
        131 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_1446 :
    rowColumnCheck integerGrams directData pair1836 1446 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair1446
    1446 pair_query1446.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair1446
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair1446
      37 60 26 55 0
      0 0 0 0
      pair_query1836.permutations pair_query1446.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair1446
        1836 1446 145 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query1446
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 55 60
        163 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 26 60
        50 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 55 37
        50 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4046 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 26 37
        163 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_1706 :
    rowColumnCheck integerGrams directData pair1836 1706 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair1706
    1706 pair_query1706.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair1706
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair1706
      37 60 33 56 0
      0 0 0 0
      pair_query1836.permutations pair_query1706.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair1706
        1836 1706 145 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query1706
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 56 60
        161 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2512 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 33 60
        48 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 56 37
        48 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 33 37
        161 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4076 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_1836 :
    rowColumnCheck integerGrams directData pair1836 1836 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair1836
    1836 pair_query1836.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair1836
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair1836
      37 60 37 60 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1836.permutations pair_query1836.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair1836
        1836 1836 145 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query1836
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 60 60
        0 0 37 60 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 37 60
        145 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 60 37
        145 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 37 37
        0 0 60 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4080 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4057 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1836_1864 :
    rowColumnCheck integerGrams directData pair1836 1864 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair1864
    1864 pair_query1864.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair1864
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair1864
      37 60 38 59 0
      0 0 0 0
      pair_query1836.permutations pair_query1864.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair1864
        1836 1864 145 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query1864
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 59 60
        8 1 7 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 38 60
        153 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 59 37
        153 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4058 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 38 37
        8 1 39 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_1891 :
    rowColumnCheck integerGrams directData pair1836 1891 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair1891
    1891 pair_query1891.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair1891
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair1891
      37 60 39 58 0
      0 0 0 0
      pair_query1836.permutations pair_query1891.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair1891
        1836 1891 145 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query1891
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 58 60
        136 1 7 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 39 60
        25 2 20 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2537 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 58 37
        25 2 27 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 39 37
        136 1 39 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1836_1917 :
    rowColumnCheck integerGrams directData pair1836 1917 = true := by
  apply row_decoded_column integerGrams directData pair1836 pair1917
    1917 pair_query1917.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1836 pair1917
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1836 pair1917
      37 60 40 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1836.permutations pair_query1917.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1836 pair1917
        1836 1917 145 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1836 pair_query1917
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 57 60
        128 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 40 60
        17 1 20 23 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 57 37
        17 1 33 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 40 37
        128 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1837_0051 :
    rowColumnCheck integerGrams directData pair1837 51 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair0051
    51 pair_query0051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair0051
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair0051
      37 61 0 51 0
      0 0 0 0
      pair_query1837.permutations pair_query0051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair0051
        1837 51 21 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query0051
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 51 61
        1 1 10 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 0 61
        20 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 51 37
        20 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4087 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 0 37
        1 1 34 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1360 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1837_0305 :
    rowColumnCheck integerGrams directData pair1837 305 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair0305
    305 pair_query0305.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair0305
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair0305
      37 61 4 47 0
      0 0 0 0
      pair_query1837.permutations pair_query0305.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair0305
        1837 305 21 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query0305
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 47 61
        5 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 4 61
        16 1 30 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 47 37
        16 1 14 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 4 37
        5 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1837_0368 :
    rowColumnCheck integerGrams directData pair1837 368 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair0368
    368 pair_query0368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair0368
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair0368
      37 61 5 48 0
      0 0 0 0
      pair_query1837.permutations pair_query0368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair0368
        1837 368 21 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query0368
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 5 48 61
        13 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2484 ordered_query3277
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 5 61
        24 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 48 37
        24 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4092 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 48 5 37
        13 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4135 ordered_query0372
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1837_0430 :
    rowColumnCheck integerGrams directData pair1837 430 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair0430
    430 pair_query0430.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair0430
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair0430
      37 61 6 49 0
      0 0 0 0
      pair_query1837.permutations pair_query0430.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair0430
        1837 430 21 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query0430
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 49 61
        141 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2485 ordered_query3344
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 6 61
        152 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 49 37
        152 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 49 6 37
        141 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4136 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1837_0491 :
    rowColumnCheck integerGrams directData pair1837 491 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair0491
    491 pair_query0491.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair0491
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair0491
      37 61 7 50 0
      0 0 0 0
      pair_query1837.permutations pair_query0491.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair0491
        1837 491 21 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query0491
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 7 50 61
        133 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2486 ordered_query3411
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 7 61
        144 2 24 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 50 37
        144 2 11 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4094 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 50 7 37
        133 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4137 ordered_query0506
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1837_0553 :
    rowColumnCheck integerGrams directData pair1837 553 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair0553
    553 pair_query0553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair0553
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair0553
      37 61 8 53 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1837.permutations pair_query0553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair0553
        1837 553 21 2 10 8 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query0553
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 53 61
        69 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2487 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 8 61
        80 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2532 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 53 37
        80 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4095 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 8 37
        69 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4140 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1837_0778 :
    rowColumnCheck integerGrams directData pair1837 778 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair0778
    778 pair_query0778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair0778
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair0778
      37 61 12 52 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1837.permutations pair_query0778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair0778
        1837 778 21 2 10 9 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query0778
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 52 61
        65 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 12 61
        84 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 52 37
        84 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4099 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 12 37
        65 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1837_1184 :
    rowColumnCheck integerGrams directData pair1837 1184 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair1184
    1184 pair_query1184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair1184
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair1184
      37 61 20 54 0
      0 0 0 0
      pair_query1837.permutations pair_query1184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair1184
        1837 1184 21 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query1184
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 54 61
        7 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query3679
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 20 61
        18 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 54 37
        18 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 54 20 37
        7 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4141 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1837_1486 :
    rowColumnCheck integerGrams directData pair1837 1486 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair1486
    1486 pair_query1486.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair1486
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair1486
      37 61 27 55 0
      0 0 0 0
      pair_query1837.permutations pair_query1486.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair1486
        1837 1486 21 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query1486
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 55 61
        39 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2506 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 27 61
        50 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 55 37
        50 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 27 37
        39 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4142 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1837_1739 :
    rowColumnCheck integerGrams directData pair1837 1739 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair1739
    1739 pair_query1739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair1739
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair1739
      37 61 34 56 0
      0 0 0 0
      pair_query1837.permutations pair_query1739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair1739
        1837 1739 21 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query1739
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 56 61
        37 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2513 ordered_query3813
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 34 61
        48 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 56 37
        48 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 56 34 37
        37 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4143 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1837_1837 :
    rowColumnCheck integerGrams directData pair1837 1837 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair1837
    1837 pair_query1837.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair1837
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair1837
      37 61 37 61 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1837.permutations pair_query1837.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair1837
        1837 1837 21 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query1837
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 61 61
        0 0 37 61 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 37 61
        21 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 61 37
        21 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 37 37
        0 0 61 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4124 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1837_1943 :
    rowColumnCheck integerGrams directData pair1837 1943 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair1943
    1943 pair_query1943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair1943
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair1943
      37 61 41 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1837.permutations pair_query1943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair1943
        1837 1943 21 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query1943
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 57 61
        4 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 41 61
        17 1 20 24 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 57 37
        17 1 34 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 41 37
        4 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1837_1974 :
    rowColumnCheck integerGrams directData pair1837 1974 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair1974
    1974 pair_query1974.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair1974
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair1974
      37 61 42 63 0
      0 0 0 0
      pair_query1837.permutations pair_query1974.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair1974
        1837 1974 21 2 10 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query1974
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 63 61
        68 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 42 61
        81 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 63 37
        81 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4129 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 42 37
        68 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1837_1997 :
    rowColumnCheck integerGrams directData pair1837 1997 = true := by
  apply row_decoded_column integerGrams directData pair1837 pair1997
    1997 pair_query1997.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1837 pair1997
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1837 pair1997
      37 61 43 62 0
      0 0 0 0
      pair_query1837.permutations pair_query1997.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1837 pair1997
        1837 1997 21 2 10 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1837 pair_query1997
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 62 61
        64 1 7 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 43 61
        85 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 62 37
        85 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 43 37
        64 1 39 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_0052 :
    rowColumnCheck integerGrams directData pair1838 52 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair0052
    52 pair_query0052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair0052
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair0052
      37 62 0 52 0
      0 0 0 0
      pair_query1838.permutations pair_query0052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair0052
        1838 52 85 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query0052
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 52 62
        1 1 10 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 0 62
        84 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 52 37
        84 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4154 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 0 37
        1 1 35 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_0311 :
    rowColumnCheck integerGrams directData pair1838 311 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair0311
    311 pair_query0311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair0311
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair0311
      37 62 4 53 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1838.permutations pair_query0311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair0311
        1838 311 85 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query0311
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 53 62
        5 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 4 62
        80 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 53 37
        80 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 4 37
        5 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1838_0547 :
    rowColumnCheck integerGrams directData pair1838 547 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair0547
    547 pair_query0547.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair0547
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair0547
      37 62 8 47 0
      0 0 0 0
      pair_query1838.permutations pair_query0547.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair0547
        1838 547 85 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query0547
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 47 62
        69 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 8 62
        16 1 30 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 47 37
        16 1 15 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 8 37
        69 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_0606 :
    rowColumnCheck integerGrams directData pair1838 606 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair0606
    606 pair_query0606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair0606
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair0606
      37 62 9 48 0
      0 0 0 0
      pair_query1838.permutations pair_query0606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair0606
        1838 606 85 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query0606
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 9 48 62
        77 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2488 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 9 62
        24 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 48 37
        24 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4163 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 9 37
        77 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4202 ordered_query0640
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_0664 :
    rowColumnCheck integerGrams directData pair1838 664 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair0664
    664 pair_query0664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair0664
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair0664
      37 62 10 49 0
      0 0 0 0
      pair_query1838.permutations pair_query0664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair0664
        1838 664 85 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query0664
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 49 62
        205 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2489 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 10 62
        152 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 49 37
        152 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4164 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 10 37
        205 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_0721 :
    rowColumnCheck integerGrams directData pair1838 721 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair0721
    721 pair_query0721.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair0721
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair0721
      37 62 11 50 0
      0 0 0 0
      pair_query1838.permutations pair_query0721.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair0721
        1838 721 85 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query0721
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 11 50 62
        197 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2490 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 11 62
        144 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 50 37
        144 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 11 37
        197 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4204 ordered_query0774
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_0777 :
    rowColumnCheck integerGrams directData pair1838 777 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair0777
    777 pair_query0777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair0777
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair0777
      37 62 12 51 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1838.permutations pair_query0777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair0777
        1838 777 85 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query0777
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 51 62
        65 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2491 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 12 62
        20 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2530 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 51 37
        20 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4166 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 12 37
        65 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1838_1230 :
    rowColumnCheck integerGrams directData pair1838 1230 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1230
    1230 pair_query1230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1230
      37 62 21 54 0
      0 0 0 0
      pair_query1838.permutations pair_query1230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1230
        1838 1230 85 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1230
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 54 62
        71 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 21 62
        18 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 54 37
        18 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 21 37
        71 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_1525 :
    rowColumnCheck integerGrams directData pair1838 1525 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1525
    1525 pair_query1525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1525
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1525
      37 62 28 55 0
      0 0 0 0
      pair_query1838.permutations pair_query1525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1525
        1838 1525 85 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1525
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 55 62
        103 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query3747
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 28 62
        50 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 55 37
        50 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4182 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 55 28 37
        103 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4209 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_1771 :
    rowColumnCheck integerGrams directData pair1838 1771 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1771
    1771 pair_query1771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1771
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1771
      37 62 35 56 0
      0 0 0 0
      pair_query1838.permutations pair_query1771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1771
        1838 1771 85 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1771
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 56 62
        101 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2514 ordered_query3814
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 35 62
        48 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 56 37
        48 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 56 35 37
        101 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4210 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_1838 :
    rowColumnCheck integerGrams directData pair1838 1838 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1838
    1838 pair_query1838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1838
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1838
      37 62 37 62 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1838.permutations pair_query1838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1838
        1838 1838 85 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1838
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 62 62
        0 0 37 62 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 37 62
        85 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 62 37
        85 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 37 37
        0 0 62 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4191 (by decide +kernel))
  · exact scalar047_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1838_1949 :
    rowColumnCheck integerGrams directData pair1838 1949 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1949
    1949 pair_query1949.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1949
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1949
      37 62 41 63 0
      0 0 0 0
      pair_query1838.permutations pair_query1949.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1949
        1838 1949 85 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1949
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 63 62
        4 1 7 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 41 62
        81 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 63 37
        81 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 41 37
        4 1 29 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1838_1968 :
    rowColumnCheck integerGrams directData pair1838 1968 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1968
    1968 pair_query1968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1968
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1968
      37 62 42 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1838.permutations pair_query1968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1968
        1838 1968 85 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1968
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 57 62
        68 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 42 62
        17 1 20 25 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 57 37
        17 1 35 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 42 37
        68 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1838_1996 :
    rowColumnCheck integerGrams directData pair1838 1996 = true := by
  apply row_decoded_column integerGrams directData pair1838 pair1996
    1996 pair_query1996.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1838 pair1996
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1838 pair1996
      37 62 43 61 0
      0 0 0 0
      pair_query1838.permutations pair_query1996.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1838 pair1996
        1838 1996 85 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1838 pair_query1996
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 61 62
        64 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 43 62
        21 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 61 37
        21 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4197 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 43 37
        64 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0053 :
    rowColumnCheck integerGrams directData pair1839 53 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0053
    53 pair_query0053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0053
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0053
      37 63 0 53 0
      0 0 0 0
      pair_query1839.permutations pair_query0053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0053
        1839 53 81 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0053
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 53 63
        1 1 10 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 0 63
        80 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 53 37
        80 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4221 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 0 37
        1 1 36 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0310 :
    rowColumnCheck integerGrams directData pair1839 310 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0310
    310 pair_query0310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0310
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0310
      37 63 4 52 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1839.permutations pair_query0310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0310
        1839 310 81 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0310
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 52 63
        5 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2483 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 4 63
        84 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2531 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 52 37
        84 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4225 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 4 37
        5 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1839_0551 :
    rowColumnCheck integerGrams directData pair1839 551 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0551
    551 pair_query0551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0551
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0551
      37 63 8 51 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1839.permutations pair_query0551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0551
        1839 551 81 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0551
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 51 63
        69 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 8 63
        20 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 51 37
        20 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 8 37
        69 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1839_0773 :
    rowColumnCheck integerGrams directData pair1839 773 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0773
    773 pair_query0773.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0773
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0773
      37 63 12 47 0
      0 0 0 0
      pair_query1839.permutations pair_query0773.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0773
        1839 773 81 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0773
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 47 63
        65 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 12 63
        16 1 30 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 47 37
        16 1 16 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 12 37
        65 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0828 :
    rowColumnCheck integerGrams directData pair1839 828 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0828
    828 pair_query0828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0828
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0828
      37 63 13 48 0
      0 0 0 0
      pair_query1839.permutations pair_query0828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0828
        1839 828 81 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0828
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 13 48 63
        73 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2492 ordered_query3279
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 13 63
        24 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 48 37
        24 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 48 13 37
        73 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4269 ordered_query0908
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0882 :
    rowColumnCheck integerGrams directData pair1839 882 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0882
    882 pair_query0882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0882
      37 63 14 49 0
      0 0 0 0
      pair_query1839.permutations pair_query0882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0882
        1839 882 81 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0882
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 49 63
        201 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2493 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 14 63
        152 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 49 37
        152 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 14 37
        201 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4270 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_0935 :
    rowColumnCheck integerGrams directData pair1839 935 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair0935
    935 pair_query0935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair0935
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair0935
      37 63 15 50 0
      0 0 0 0
      pair_query1839.permutations pair_query0935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair0935
        1839 935 81 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query0935
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 15 50 63
        193 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2494 ordered_query3413
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 15 63
        144 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 50 37
        144 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 50 15 37
        193 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4271 ordered_query1042
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1275 :
    rowColumnCheck integerGrams directData pair1839 1275 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1275
    1275 pair_query1275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1275
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1275
      37 63 22 54 0
      0 0 0 0
      pair_query1839.permutations pair_query1275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1275
        1839 1275 81 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1275
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 54 63
        67 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query3681
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 22 63
        18 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 54 37
        18 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 54 22 37
        67 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4275 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1563 :
    rowColumnCheck integerGrams directData pair1839 1563 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1563
    1563 pair_query1563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1563
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1563
      37 63 29 55 0
      0 0 0 0
      pair_query1839.permutations pair_query1563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1563
        1839 1563 81 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1563
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 55 63
        99 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query3748
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 29 63
        50 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 55 37
        50 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4250 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 55 29 37
        99 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4276 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1839_1802 :
    rowColumnCheck integerGrams directData pair1839 1802 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1802
    1802 pair_query1802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1802
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1802
      37 63 36 56 0
      0 0 0 0
      pair_query1839.permutations pair_query1802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1802
        1839 1802 81 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1802
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 56 63
        97 3 7 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2515 ordered_query3815
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 36 63
        48 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 56 37
        48 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 56 36 37
        97 3 16 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4277 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0290 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1839 :
    rowColumnCheck integerGrams directData pair1839 1839 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1839
    1839 pair_query1839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1839
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1839
      37 63 37 63 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1839.permutations pair_query1839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1839
        1839 1839 81 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1839
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 63 63
        0 0 37 63 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 37 63
        81 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 63 37
        81 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 37 37
        0 0 63 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4258 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1839_1948 :
    rowColumnCheck integerGrams directData pair1839 1948 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1948
    1948 pair_query1948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1948
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1948
      37 63 41 62 0
      0 0 0 0
      pair_query1839.permutations pair_query1948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1948
        1839 1948 81 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1948
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 62 63
        4 1 7 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 41 63
        85 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 62 37
        85 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4262 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 41 37
        4 1 39 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1972 :
    rowColumnCheck integerGrams directData pair1839 1972 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1972
    1972 pair_query1972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1972
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1972
      37 63 42 61 0
      0 0 0 0
      pair_query1839.permutations pair_query1972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1972
        1839 1972 81 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1972
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 61 63
        68 1 7 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 42 63
        21 2 20 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 61 37
        21 2 27 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 42 37
        68 1 39 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1839_1992 :
    rowColumnCheck integerGrams directData pair1839 1992 = true := by
  apply row_decoded_column integerGrams directData pair1839 pair1992
    1992 pair_query1992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1839 pair1992
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1839 pair1992
      37 63 43 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1839.permutations pair_query1992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1839 pair1992
        1839 1992 81 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1839 pair_query1992
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 57 63
        64 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 43 63
        17 1 20 26 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 57 37
        17 1 36 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4264 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 43 37
        64 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1840_0054 :
    rowColumnCheck integerGrams directData pair1840 54 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair0054
    54 pair_query0054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair0054
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair0054
      37 64 0 54 0
      0 0 0 0
      pair_query1840.permutations pair_query0054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair0054
        1840 54 19 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query0054
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 54 64
        1 1 10 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 0 64
        18 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 54 37
        18 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4288 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 0 37
        1 1 37 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1480 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1840_0983 :
    rowColumnCheck integerGrams directData pair1840 983 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair0983
    983 pair_query0983.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair0983
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair0983
      37 64 16 47 0
      0 0 0 0
      pair_query1840.permutations pair_query0983.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair0983
        1840 983 19 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query0983
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 47 64
        3 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 16 64
        16 1 30 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 47 37
        16 1 17 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 16 37
        3 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1840_1034 :
    rowColumnCheck integerGrams directData pair1840 1034 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1034
    1034 pair_query1034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1034
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1034
      37 64 17 48 0
      0 0 0 0
      pair_query1840.permutations pair_query1034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1034
        1840 1034 19 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1034
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 48 64
        11 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 17 64
        24 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 48 37
        24 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4305 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 17 37
        11 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4336 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1840_1084 :
    rowColumnCheck integerGrams directData pair1840 1084 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1084
    1084 pair_query1084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1084
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1084
      37 64 18 49 0
      0 0 0 0
      pair_query1840.permutations pair_query1084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1084
        1840 1084 19 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1084
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 49 64
        139 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 18 64
        152 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 49 37
        152 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4306 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 18 37
        139 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4337 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1840_1133 :
    rowColumnCheck integerGrams directData pair1840 1133 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1133
    1133 pair_query1133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1133
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1133
      37 64 19 50 0
      0 0 0 0
      pair_query1840.permutations pair_query1133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1133
        1840 1133 19 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1133
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 50 64
        131 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 19 64
        144 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 50 37
        144 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4307 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 19 37
        131 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4338 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1840_1181 :
    rowColumnCheck integerGrams directData pair1840 1181 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1181
    1181 pair_query1181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1181
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1181
      37 64 20 51 0
      0 0 0 0
      pair_query1840.permutations pair_query1181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1181
        1840 1181 19 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1181
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 51 64
        7 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query3481
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 20 64
        20 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query1404
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 20 51 37
        20 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4308 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 51 20 37
        7 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4339 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1840_1228 :
    rowColumnCheck integerGrams directData pair1840 1228 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1228
    1228 pair_query1228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1228
      37 64 21 52 0
      0 0 0 0
      pair_query1840.permutations pair_query1228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1228
        1840 1228 19 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1228
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 52 64
        71 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 21 64
        84 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query1471
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 21 52 37
        84 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4309 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 21 37
        71 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4340 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1840_1274 :
    rowColumnCheck integerGrams directData pair1840 1274 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1274
    1274 pair_query1274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1274
      37 64 22 53 0
      0 0 0 0
      pair_query1840.permutations pair_query1274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1274
        1840 1274 19 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1274
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 53 64
        67 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query3615
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 22 64
        80 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query1538
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 22 53 37
        80 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4310 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 53 22 37
        67 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4341 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1840_1321 :
    rowColumnCheck integerGrams directData pair1840 1321 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1321
    1321 pair_query1321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1321
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1321
      37 64 23 56 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1840.permutations pair_query1321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1321
        1840 1321 19 2 10 8 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1321
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 56 64
        35 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2502 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 23 64
        48 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2535 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 56 37
        48 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4311 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 23 37
        35 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4344 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1840_1600 :
    rowColumnCheck integerGrams directData pair1840 1600 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1600
    1600 pair_query1600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1600
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1600
      37 64 30 55 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1840.permutations pair_query1600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1600
        1840 1600 19 2 10 9 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1600
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 55 64
        33 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 30 64
        50 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 55 37
        50 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 30 37
        33 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4343 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1840_1840 :
    rowColumnCheck integerGrams directData pair1840 1840 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair1840
    1840 pair_query1840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair1840
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair1840
      37 64 37 64 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1840.permutations pair_query1840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair1840
        1840 1840 19 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query1840
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 64 64
        0 0 37 64 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 37 64
        19 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 64 37
        19 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 37 37
        0 0 64 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4352 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4325 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1840_2015 :
    rowColumnCheck integerGrams directData pair1840 2015 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair2015
    2015 pair_query2015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair2015
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair2015
      37 64 44 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1840.permutations pair_query2015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair2015
        1840 2015 19 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query2015
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 57 64
        2 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 44 64
        17 1 20 27 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 57 37
        17 1 37 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 44 37
        2 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4345 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1840_2046 :
    rowColumnCheck integerGrams directData pair1840 2046 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair2046
    2046 pair_query2046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair2046
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair2046
      37 64 45 66 0
      0 0 0 0
      pair_query1840.permutations pair_query2046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair2046
        1840 2046 19 2 10 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query2046
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 66 64
        34 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 45 64
        49 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 66 37
        49 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4333 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 45 37
        34 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1840_2066 :
    rowColumnCheck integerGrams directData pair1840 2066 = true := by
  apply row_decoded_column integerGrams directData pair1840 pair2066
    2066 pair_query2066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1840 pair2066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1840 pair2066
      37 64 46 65 0
      0 0 0 0
      pair_query1840.permutations pair_query2066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1840 pair2066
        1840 2066 19 2 10 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1840 pair_query2066
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 65 64
        32 1 7 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 46 64
        51 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 65 37
        51 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4334 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 46 37
        32 1 39 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4353 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_0055 :
    rowColumnCheck integerGrams directData pair1841 55 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair0055
    55 pair_query0055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair0055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair0055
      37 65 0 55 0
      0 0 0 0
      pair_query1841.permutations pair_query0055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair0055
        1841 55 51 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query0055
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 55 65
        1 1 10 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 0 65
        50 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 55 37
        50 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4355 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 0 37
        1 1 38 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1520 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_0992 :
    rowColumnCheck integerGrams directData pair1841 992 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair0992
    992 pair_query0992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair0992
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair0992
      37 65 16 56 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1841.permutations pair_query0992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair0992
        1841 992 51 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query0992
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 56 65
        3 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 16 65
        48 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 56 37
        48 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4371 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 16 37
        3 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_1841_1312 :
    rowColumnCheck integerGrams directData pair1841 1312 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1312
    1312 pair_query1312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1312
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1312
      37 65 23 47 0
      0 0 0 0
      pair_query1841.permutations pair_query1312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1312
        1841 1312 51 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1312
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 47 65
        35 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 23 65
        16 1 30 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 47 37
        16 1 18 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 23 37
        35 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_1356 :
    rowColumnCheck integerGrams directData pair1841 1356 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1356
    1356 pair_query1356.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1356
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1356
      37 65 24 48 0
      0 0 0 0
      pair_query1841.permutations pair_query1356.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1356
        1841 1356 51 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1356
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 48 65
        43 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query3281
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 24 65
        24 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 48 37
        24 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 48 24 37
        43 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4403 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_1399 :
    rowColumnCheck integerGrams directData pair1841 1399 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1399
    1399 pair_query1399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1399
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1399
      37 65 25 49 0
      0 0 0 0
      pair_query1841.permutations pair_query1399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1399
        1841 1399 51 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1399
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 49 65
        171 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 25 65
        152 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 49 37
        152 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 25 37
        171 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1841_1441 :
    rowColumnCheck integerGrams directData pair1841 1441 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1441
    1441 pair_query1441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1441
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1441
      37 65 26 50 0
      0 0 0 0
      pair_query1841.permutations pair_query1441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1441
        1841 1441 51 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1441
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 50 65
        163 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 26 65
        144 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 50 37
        144 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 26 37
        163 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_1482 :
    rowColumnCheck integerGrams directData pair1841 1482 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1482
    1482 pair_query1482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1482
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1482
      37 65 27 51 0
      0 0 0 0
      pair_query1841.permutations pair_query1482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1482
        1841 1482 51 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1482
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 51 65
        39 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2506 ordered_query3482
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 27 65
        20 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 51 37
        20 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 51 27 37
        39 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4406 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_1522 :
    rowColumnCheck integerGrams directData pair1841 1522 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1522
    1522 pair_query1522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1522
      37 65 28 52 0
      0 0 0 0
      pair_query1841.permutations pair_query1522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1522
        1841 1522 51 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1522
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 52 65
        103 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query3549
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 28 65
        84 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 52 37
        84 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4383 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 52 28 37
        103 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4407 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_1561 :
    rowColumnCheck integerGrams directData pair1841 1561 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1561
    1561 pair_query1561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1561
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1561
      37 65 29 53 0
      0 0 0 0
      pair_query1841.permutations pair_query1561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1561
        1841 1561 51 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1561
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 53 65
        99 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query3616
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 29 65
        80 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 53 37
        80 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 53 29 37
        99 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4408 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_1599 :
    rowColumnCheck integerGrams directData pair1841 1599 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1599
    1599 pair_query1599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1599
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1599
      37 65 30 54 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1841.permutations pair_query1599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1599
        1841 1599 51 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1599
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 54 65
        33 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2509 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 30 65
        18 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2533 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 54 37
        18 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4385 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 30 37
        33 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4409 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1841_1841 :
    rowColumnCheck integerGrams directData pair1841 1841 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair1841
    1841 pair_query1841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair1841
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair1841
      37 65 37 65 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1841.permutations pair_query1841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair1841
        1841 1841 51 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query1841
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 65 65
        0 0 37 65 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 37 65
        51 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 65 37
        51 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4392 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 37 37
        0 0 65 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4392 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1841_2024 :
    rowColumnCheck integerGrams directData pair1841 2024 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair2024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair2024
      37 65 44 66 0
      0 0 0 0
      pair_query1841.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair2024
        1841 2024 51 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 66 65
        2 1 7 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 44 65
        49 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 66 37
        49 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 44 37
        2 1 29 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1841_2037 :
    rowColumnCheck integerGrams directData pair1841 2037 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair2037
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair2037
      37 65 45 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1841.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair2037
        1841 2037 51 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 57 65
        34 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 45 65
        17 1 20 28 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 57 37
        17 1 38 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 45 37
        34 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4412 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_1841_2065 :
    rowColumnCheck integerGrams directData pair1841 2065 = true := by
  apply row_decoded_column integerGrams directData pair1841 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1841 pair2065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1841 pair2065
      37 65 46 64 0
      0 0 0 0
      pair_query1841.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1841 pair2065
        1841 2065 51 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1841 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 64 65
        32 1 7 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 46 65
        19 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 64 37
        19 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4401 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 46 37
        32 1 29 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_0056 :
    rowColumnCheck integerGrams directData pair1842 56 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair0056
    56 pair_query0056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair0056
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair0056
      37 66 0 56 0
      0 0 0 0
      pair_query1842.permutations pair_query0056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair0056
        1842 56 49 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query0056
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 56 66
        1 1 10 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2479 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 0 66
        48 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query0066
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 0 56 37
        48 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4422 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 0 37
        1 1 39 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_0991 :
    rowColumnCheck integerGrams directData pair1842 991 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair0991
    991 pair_query0991.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair0991
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair0991
      37 66 16 55 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query1842.permutations pair_query0991.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair0991
        1842 991 49 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query0991
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 55 66
        3 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2495 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 16 66
        50 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2534 ordered_query1138
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 16 55 37
        50 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4438 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 16 37
        3 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4477 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_1842_1319 :
    rowColumnCheck integerGrams directData pair1842 1319 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1319
    1319 pair_query1319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1319
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1319
      37 66 23 54 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query1842.permutations pair_query1319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1319
        1842 1319 49 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1319
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 54 66
        35 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query3684
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 23 66
        18 2 24 8 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 54 37
        18 2 19 21 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 54 23 37
        35 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4476 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1842_1592 :
    rowColumnCheck integerGrams directData pair1842 1592 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1592
    1592 pair_query1592.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1592
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1592
      37 66 30 47 0
      0 0 0 0
      pair_query1842.permutations pair_query1592.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1592
        1842 1592 49 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1592
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 47 66
        33 2 10 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query3215
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 30 66
        16 1 30 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 47 37
        16 1 19 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 47 30 37
        33 2 25 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4469 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_1629 :
    rowColumnCheck integerGrams directData pair1842 1629 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1629
    1629 pair_query1629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1629
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1629
      37 66 31 48 0
      0 0 0 0
      pair_query1842.permutations pair_query1629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1629
        1842 1629 49 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1629
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 48 66
        41 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2510 ordered_query3282
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 31 66
        24 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 48 37
        24 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4453 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 48 31 37
        41 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4470 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_1665 :
    rowColumnCheck integerGrams directData pair1842 1665 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1665
    1665 pair_query1665.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1665
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1665
      37 66 32 49 0
      0 0 0 0
      pair_query1842.permutations pair_query1665.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1665
        1842 1665 49 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1665
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 49 66
        169 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query3349
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 32 66
        152 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 49 37
        152 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4454 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 49 32 37
        169 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4471 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_1700 :
    rowColumnCheck integerGrams directData pair1842 1700 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1700
    1700 pair_query1700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1700
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1700
      37 66 33 50 0
      0 0 0 0
      pair_query1842.permutations pair_query1700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1700
        1842 1700 49 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1700
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 50 66
        161 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2512 ordered_query3416
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 33 66
        144 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 50 37
        144 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 50 33 37
        161 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4472 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_1734 :
    rowColumnCheck integerGrams directData pair1842 1734 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1734
    1734 pair_query1734.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1734
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1734
      37 66 34 51 0
      0 0 0 0
      pair_query1842.permutations pair_query1734.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1734
        1842 1734 49 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1734
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 51 66
        37 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2513 ordered_query3483
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 34 66
        20 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 51 37
        20 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4456 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 51 34 37
        37 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4473 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_1767 :
    rowColumnCheck integerGrams directData pair1842 1767 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1767
    1767 pair_query1767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1767
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1767
      37 66 35 52 0
      0 0 0 0
      pair_query1842.permutations pair_query1767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1767
        1842 1767 49 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1767
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 52 66
        101 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2514 ordered_query3550
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 35 66
        84 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query2411
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 35 52 37
        84 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4457 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 52 35 37
        101 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4474 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_1799 :
    rowColumnCheck integerGrams directData pair1842 1799 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1799
    1799 pair_query1799.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1799
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1799
      37 66 36 53 0
      0 0 0 0
      pair_query1842.permutations pair_query1799.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1799
        1842 1799 49 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1799
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 53 66
        97 3 7 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2515 ordered_query3617
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 36 66
        80 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query2478
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 36 53 37
        80 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4458 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 53 36 37
        97 3 17 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4475 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_1842 :
    rowColumnCheck integerGrams directData pair1842 1842 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair1842
    1842 pair_query1842.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair1842
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair1842
      37 66 37 66 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query1842.permutations pair_query1842.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair1842
        1842 1842 49 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query1842
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 66 66
        0 0 37 66 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 37 66
        49 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 66 37
        49 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4459 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 37 37
        0 0 66 37 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4488 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4459 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_1842_2023 :
    rowColumnCheck integerGrams directData pair1842 2023 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair2023
    2023 pair_query2023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair2023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair2023
      37 66 44 65 0
      0 0 0 0
      pair_query1842.permutations pair_query2023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair2023
        1842 2023 49 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query2023
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 65 66
        2 1 7 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 65 44 66
        51 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2544 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 65 37
        51 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4466 ordered_query4392
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 44 37
        2 1 39 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_2044 :
    rowColumnCheck integerGrams directData pair1842 2044 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair2044
    2044 pair_query2044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair2044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair2044
      37 66 45 64 0
      0 0 0 0
      pair_query1842.permutations pair_query2044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair2044
        1842 2044 49 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query2044
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 64 66
        34 1 7 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 45 66
        19 2 20 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 64 37
        19 2 27 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4467 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 45 37
        34 1 39 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1577 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1842_2058 :
    rowColumnCheck integerGrams directData pair1842 2058 = true := by
  apply row_decoded_column integerGrams directData pair1842 pair2058
    2058 pair_query2058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1842 pair2058
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1842 pair2058
      37 66 46 57 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query1842.permutations pair_query2058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1842 pair2058
        1842 2058 49 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1842 pair_query2058
        holo_map049 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 57 66
        32 1 7 9 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 46 66
        17 1 20 29 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 57 37
        17 1 39 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 46 37
        32 1 19 17 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4479 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0777 (by decide +kernel))
  · exact scalar047_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
