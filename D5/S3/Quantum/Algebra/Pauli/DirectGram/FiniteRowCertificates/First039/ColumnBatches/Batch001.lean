/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First039/ColumnBatches/Batch001.coefficient_1893_0113
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Entries039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1893_0113 :
    rowColumnCheck integerGrams directData pair1893 113 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair0113
    113 pair_query0113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair0113
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair0113
      39 60 1 47 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1893.permutations pair_query0113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair0113
        1893 113 25 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query0113
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 47 60
        129 2 18 20 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2614 ordered_query3209
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 1 60
        152 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 47 39
        152 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 47 1 39
        129 2 25 9 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query4067 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1893_0181 :
    rowColumnCheck integerGrams directData pair1893 181 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair0181
    181 pair_query0181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair0181
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair0181
      39 60 2 50 0
      0 0 0 0
      pair_query1893.permutations pair_query0181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair0181
        1893 181 25 2 12 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query0181
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 50 60
        1 1 12 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 2 60
        24 2 26 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2663 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 50 39
        24 2 19 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 2 39
        1 1 33 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1322 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1893_0244 :
    rowColumnCheck integerGrams directData pair1893 244 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair0244
    244 pair_query0244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair0244
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair0244
      39 60 3 49 0
      0 0 0 0
      pair_query1893.permutations pair_query0244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair0244
        1893 244 25 2 12 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query0244
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 3 49 60
        9 2 18 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2616 ordered_query3343
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 3 60
        16 1 32 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 49 39
        16 1 13 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 49 3 39
        9 2 27 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4069 ordered_query0240
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1893_0371 :
    rowColumnCheck integerGrams directData pair1893 371 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair0371
    371 pair_query0371.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair0371
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair0371
      39 60 5 51 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1893.permutations pair_query0371.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair0371
        1893 371 25 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query0371
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 5 51 60
        133 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2618 ordered_query3477
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 5 60
        156 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2664 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 51 39
        156 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4025 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 51 5 39
        133 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4071 ordered_query0374
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1893_0610 :
    rowColumnCheck integerGrams directData pair1893 610 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair0610
    610 pair_query0610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair0610
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair0610
      39 60 9 52 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1893.permutations pair_query0610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair0610
        1893 610 25 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query0610
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 52 60
        197 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2622 ordered_query3544
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 9 60
        220 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2665 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 52 39
        220 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4029 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 52 9 39
        197 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4072 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1893_0833 :
    rowColumnCheck integerGrams directData pair1893 833 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair0833
    833 pair_query0833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair0833
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair0833
      39 60 13 53 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1893.permutations pair_query0833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair0833
        1893 833 25 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query0833
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 53 60
        193 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2626 ordered_query3611
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 13 60
        216 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query0931
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 13 53 39
        216 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4033 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 53 13 39
        193 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4073 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1893_1040 :
    rowColumnCheck integerGrams directData pair1893 1040 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair1040
    1040 pair_query1040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair1040
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair1040
      39 60 17 54 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1893.permutations pair_query1040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair1040
        1893 1040 25 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query1040
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 17 54 60
        131 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2630 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 54 17 60
        154 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2667 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 54 39
        154 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4037 ordered_query3657
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 17 39
        131 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query1178
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1893_1363 :
    rowColumnCheck integerGrams directData pair1893 1363 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair1363
    1363 pair_query1363.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair1363
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair1363
      39 60 24 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1893.permutations pair_query1363.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair1363
        1893 1363 25 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query1363
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 24 55 60
        163 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2637 ordered_query3745
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 55 24 60
        186 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2668 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 55 39
        186 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4044 ordered_query3724
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 55 24 39
        163 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4075 ordered_query1647
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1893_1637 :
    rowColumnCheck integerGrams directData pair1893 1637 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair1637
    1637 pair_query1637.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair1637
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair1637
      39 60 31 56 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1893.permutations pair_query1637.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair1637
        1893 1637 25 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query1637
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 31 56 60
        161 3 9 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2644 ordered_query3812
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 56 31 60
        184 3 16 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2669 ordered_query2137
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 31 56 39
        184 3 10 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4051 ordered_query3791
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 56 31 39
        161 3 16 4 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4076 ordered_query2116
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0292 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1893_1834 :
    rowColumnCheck integerGrams directData pair1893 1834 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair1834
    1834 pair_query1834.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair1834
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair1834
      39 60 37 58 0
      0 0 0 0
      pair_query1893.permutations pair_query1834.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair1834
        1893 1834 25 2 12 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query1834
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 58 60
        136 1 17 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2650 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 58 37 60
        145 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2671 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 58 39
        145 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query3925
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 37 39
        136 1 39 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1567 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1893_1862 :
    rowColumnCheck integerGrams directData pair1893 1862 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair1862
    1862 pair_query1862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair1862
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair1862
      39 60 38 57 0
      0 0 0 0
      pair_query1893.permutations pair_query1862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair1862
        1893 1862 25 2 12 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query1862
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 57 60
        128 1 27 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2651 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 57 38 60
        153 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2670 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 57 39
        153 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4058 ordered_query3858
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 38 39
        128 1 19 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0797 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1893_1893 :
    rowColumnCheck integerGrams directData pair1893 1893 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair1893
    1893 pair_query1893.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair1893
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair1893
      39 60 39 60 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1893.permutations pair_query1893.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair1893
        1893 1893 25 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query1893
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 60 60
        0 0 39 60 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 60 39 60
        25 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2673 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 60 39
        25 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query4059
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 39 39
        0 0 60 39 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4059 (by decide +kernel))
  · exact scalar056_15

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1893_1919 :
    rowColumnCheck integerGrams directData pair1893 1919 = true := by
  apply row_decoded_column integerGrams directData pair1893 pair1919
    1919 pair_query1919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1893 pair1919
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1893 pair1919
      39 60 40 59 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1893.permutations pair_query1919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1893 pair1919
        1893 1919 25 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1893 pair_query1919
        holo_map025 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 59 60
        8 1 27 29 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2653 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 40 60
        17 1 22 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2672 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 59 39
        17 1 33 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 40 39
        8 1 39 37 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4079 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1597 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1894_0182 :
    rowColumnCheck integerGrams directData pair1894 182 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair0182
    182 pair_query0182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair0182
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair0182
      39 61 2 51 0
      0 0 0 0
      pair_query1894.permutations pair_query0182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair0182
        1894 182 157 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query0182
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 51 61
        1 1 12 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 2 61
        156 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2664 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 51 39
        156 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4089 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 2 39
        1 1 34 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1362 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1894_0307 :
    rowColumnCheck integerGrams directData pair1894 307 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair0307
    307 pair_query0307.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair0307
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair0307
      39 61 4 49 0
      0 0 0 0
      pair_query1894.permutations pair_query0307.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair0307
        1894 307 157 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query0307
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 49 61
        141 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2617 ordered_query3344
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 4 61
        16 1 32 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 49 39
        16 1 14 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 49 4 39
        141 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4136 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1894_0370 :
    rowColumnCheck integerGrams directData pair1894 370 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair0370
    370 pair_query0370.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair0370
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair0370
      39 61 5 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1894.permutations pair_query0370.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair0370
        1894 370 157 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query0370
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 5 50 61
        133 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2618 ordered_query3411
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 5 61
        24 2 26 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2663 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 50 39
        24 2 11 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4092 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 50 5 39
        133 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4137 ordered_query0374
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1894_0428 :
    rowColumnCheck integerGrams directData pair1894 428 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair0428
    428 pair_query0428.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair0428
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair0428
      39 61 6 47 0
      0 0 0 0
      pair_query1894.permutations pair_query0428.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair0428
        1894 428 157 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query0428
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 47 61
        5 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2619 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 6 61
        152 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 47 39
        152 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 6 39
        5 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1894_0489 :
    rowColumnCheck integerGrams directData pair1894 489 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair0489
    489 pair_query0489.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair0489
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair0489
      39 61 7 48 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1894.permutations pair_query0489.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair0489
        1894 489 157 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query0489
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 7 48 61
        13 3 9 14 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2620 ordered_query3277
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 7 61
        144 2 26 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 48 39
        144 2 11 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4094 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 48 7 39
        13 3 17 4 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4135 ordered_query0508
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1894_0668 :
    rowColumnCheck integerGrams directData pair1894 668 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair0668
    668 pair_query0668.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair0668
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair0668
      39 61 10 53 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1894.permutations pair_query0668.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair0668
        1894 668 157 3 7 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query0668
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 53 61
        69 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2623 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 10 61
        216 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2666 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 53 39
        216 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4097 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 10 39
        69 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4140 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1894_0885 :
    rowColumnCheck integerGrams directData pair1894 885 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair0885
    885 pair_query0885.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair0885
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair0885
      39 61 14 52 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1894.permutations pair_query0885.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair0885
        1894 885 157 3 7 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query0885
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 52 61
        65 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 14 61
        220 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2665 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 52 39
        220 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4101 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 14 39
        65 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1894_1894 :
    rowColumnCheck integerGrams directData pair1894 1894 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair1894
    1894 pair_query1894.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair1894
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair1894
      39 61 39 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1894.permutations pair_query1894.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair1894
        1894 1894 157 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query1894
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 61 61
        0 0 39 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 39 61
        157 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2674 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 61 39
        157 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 39 39
        0 0 61 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4126 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1894_1945 :
    rowColumnCheck integerGrams directData pair1894 1945 = true := by
  apply row_decoded_column integerGrams directData pair1894 pair1945
    1945 pair_query1945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1894 pair1945
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1894 pair1945
      39 61 41 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1894.permutations pair_query1945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1894 pair1945
        1894 1945 157 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1894 pair_query1945
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 59 61
        140 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2654 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 41 61
        17 1 22 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0904 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 59 39
        17 1 34 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 41 39
        140 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1895_0183 :
    rowColumnCheck integerGrams directData pair1895 183 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0183
    183 pair_query0183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0183
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0183
      39 62 2 52 0
      0 0 0 0
      pair_query1895.permutations pair_query0183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0183
        1895 183 221 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0183
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 52 62
        1 1 12 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 2 62
        220 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2665 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 52 39
        220 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 2 39
        1 1 35 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1402 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1895_0434 :
    rowColumnCheck integerGrams directData pair1895 434 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0434
    434 pair_query0434.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0434
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0434
      39 62 6 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1895.permutations pair_query0434.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0434
        1895 434 221 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0434
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 53 62
        5 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2619 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 6 62
        216 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 53 39
        216 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4160 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 6 39
        5 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1895_0549 :
    rowColumnCheck integerGrams directData pair1895 549 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0549
    549 pair_query0549.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0549
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0549
      39 62 8 49 0
      0 0 0 0
      pair_query1895.permutations pair_query0549.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0549
        1895 549 221 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0549
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 49 62
        205 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2621 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 8 62
        16 1 32 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 49 39
        16 1 15 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 8 39
        205 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4203 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1895_0608 :
    rowColumnCheck integerGrams directData pair1895 608 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0608
    608 pair_query0608.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0608
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0608
      39 62 9 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1895.permutations pair_query0608.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0608
        1895 608 221 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0608
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 9 50 62
        197 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2622 ordered_query3412
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 9 62
        24 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2663 ordered_query0665
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 9 50 39
        24 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4163 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 50 9 39
        197 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4204 ordered_query0642
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1895_0662 :
    rowColumnCheck integerGrams directData pair1895 662 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0662
    662 pair_query0662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0662
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0662
      39 62 10 47 0
      0 0 0 0
      pair_query1895.permutations pair_query0662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0662
        1895 662 221 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0662
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 47 62
        69 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 10 62
        152 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 47 39
        152 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4164 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 10 39
        69 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4201 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1895_0719 :
    rowColumnCheck integerGrams directData pair1895 719 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0719
    719 pair_query0719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0719
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0719
      39 62 11 48 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1895.permutations pair_query0719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0719
        1895 719 221 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0719
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 11 48 62
        77 3 9 14 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2624 ordered_query3278
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 11 62
        144 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query0799
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 11 48 39
        144 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4165 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 48 11 39
        77 3 17 4 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4202 ordered_query0776
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1895_0884 :
    rowColumnCheck integerGrams directData pair1895 884 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair0884
    884 pair_query0884.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair0884
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair0884
      39 62 14 51 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1895.permutations pair_query0884.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair0884
        1895 884 221 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query0884
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 51 62
        65 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2627 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 14 62
        156 3 16 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2664 ordered_query1000
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 14 51 39
        156 3 12 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4168 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 14 39
        65 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4205 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1895_1895 :
    rowColumnCheck integerGrams directData pair1895 1895 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair1895
    1895 pair_query1895.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair1895
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair1895
      39 62 39 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1895.permutations pair_query1895.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair1895
        1895 1895 221 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query1895
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 62 62
        0 0 39 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 62 39 62
        221 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2675 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 62 39
        221 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query4193
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 39 39
        0 0 62 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4193 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1895_1970 :
    rowColumnCheck integerGrams directData pair1895 1970 = true := by
  apply row_decoded_column integerGrams directData pair1895 pair1970
    1970 pair_query1970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1895 pair1970
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1895 pair1970
      39 62 42 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1895.permutations pair_query1970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1895 pair1970
        1895 1970 221 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1895 pair_query1970
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 59 62
        204 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 42 62
        17 1 22 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 59 39
        17 1 35 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 42 39
        204 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4213 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1896_0184 :
    rowColumnCheck integerGrams directData pair1896 184 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0184
    184 pair_query0184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0184
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0184
      39 63 2 53 0
      0 0 0 0
      pair_query1896.permutations pair_query0184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0184
        1896 184 217 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0184
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 53 63
        1 1 12 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 2 63
        216 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 53 39
        216 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4223 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 2 39
        1 1 36 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1442 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1896_0433 :
    rowColumnCheck integerGrams directData pair1896 433 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0433
    433 pair_query0433.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0433
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0433
      39 63 6 52 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1896.permutations pair_query0433.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0433
        1896 433 217 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0433
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 52 63
        5 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2619 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 6 63
        220 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2665 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 52 39
        220 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4227 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 6 39
        5 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1896_0666 :
    rowColumnCheck integerGrams directData pair1896 666 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0666
    666 pair_query0666.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0666
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0666
      39 63 10 51 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1896.permutations pair_query0666.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0666
        1896 666 217 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0666
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 51 63
        69 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 10 63
        156 3 16 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2664 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 51 39
        156 3 13 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4231 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 10 39
        69 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1896_0775 :
    rowColumnCheck integerGrams directData pair1896 775 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0775
    775 pair_query0775.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0775
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0775
      39 63 12 49 0
      0 0 0 0
      pair_query1896.permutations pair_query0775.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0775
        1896 775 217 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0775
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 49 63
        201 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query3346
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 12 63
        16 1 32 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 49 39
        16 1 16 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 49 12 39
        201 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4270 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1896_0830 :
    rowColumnCheck integerGrams directData pair1896 830 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0830
    830 pair_query0830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0830
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0830
      39 63 13 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1896.permutations pair_query0830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0830
        1896 830 217 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0830
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 13 50 63
        193 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2626 ordered_query3413
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 13 63
        24 2 26 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2663 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 50 39
        24 2 13 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4234 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 50 13 39
        193 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4271 ordered_query0910
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1896_0880 :
    rowColumnCheck integerGrams directData pair1896 880 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0880
    880 pair_query0880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0880
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0880
      39 63 14 47 0
      0 0 0 0
      pair_query1896.permutations pair_query0880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0880
        1896 880 217 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0880
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 47 63
        65 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 14 63
        152 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 47 39
        152 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 14 39
        65 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1896_0933 :
    rowColumnCheck integerGrams directData pair1896 933 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair0933
    933 pair_query0933.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair0933
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair0933
      39 63 15 48 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1896.permutations pair_query0933.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair0933
        1896 933 217 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query0933
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 15 48 63
        73 3 9 14 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2628 ordered_query3279
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 15 63
        144 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 48 39
        144 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 48 15 39
        73 3 17 4 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4269 ordered_query1044
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1896_1896 :
    rowColumnCheck integerGrams directData pair1896 1896 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair1896
    1896 pair_query1896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair1896
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair1896
      39 63 39 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1896.permutations pair_query1896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair1896
        1896 1896 217 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query1896
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 63 63
        0 0 39 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 39 63
        217 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2676 ordered_query2676
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 39 63 39
        217 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4260 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 39 39
        0 0 63 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4260 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1896_1994 :
    rowColumnCheck integerGrams directData pair1896 1994 = true := by
  apply row_decoded_column integerGrams directData pair1896 pair1994
    1994 pair_query1994.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1896 pair1994
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1896 pair1994
      39 63 43 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1896.permutations pair_query1994.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1896 pair1994
        1896 1994 217 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1896 pair_query1994
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 43 59 63
        200 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2656 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 43 63
        17 1 22 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0906 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 59 39
        17 1 36 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 43 39
        200 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4280 ordered_query2920
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1897_0185 :
    rowColumnCheck integerGrams directData pair1897 185 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair0185
    185 pair_query0185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair0185
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair0185
      39 64 2 54 0
      0 0 0 0
      pair_query1897.permutations pair_query0185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair0185
        1897 185 155 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query0185
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 54 64
        1 1 12 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 54 2 64
        154 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2667 ordered_query0198
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 2 54 39
        154 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4290 ordered_query3657
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 2 39
        1 1 37 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1482 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1897_0985 :
    rowColumnCheck integerGrams directData pair1897 985 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair0985
    985 pair_query0985.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair0985
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair0985
      39 64 16 49 0
      0 0 0 0
      pair_query1897.permutations pair_query0985.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair0985
        1897 985 155 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query0985
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 16 49 64
        139 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2629 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 16 64
        16 1 32 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 49 39
        16 1 17 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 16 39
        139 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4337 ordered_query1111
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1897_1036 :
    rowColumnCheck integerGrams directData pair1897 1036 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair1036
    1036 pair_query1036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair1036
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair1036
      39 64 17 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1897.permutations pair_query1036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair1036
        1897 1036 155 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query1036
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 17 50 64
        131 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2630 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 17 64
        24 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2663 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 50 39
        24 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4305 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 17 39
        131 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4338 ordered_query1178
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1897_1082 :
    rowColumnCheck integerGrams directData pair1897 1082 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair1082
    1082 pair_query1082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair1082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair1082
      39 64 18 47 0
      0 0 0 0
      pair_query1897.permutations pair_query1082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair1082
        1897 1082 155 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query1082
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 47 64
        3 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2631 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 18 64
        152 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 47 39
        152 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4306 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 18 39
        3 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1897_1131 :
    rowColumnCheck integerGrams directData pair1897 1131 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair1131
    1131 pair_query1131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair1131
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair1131
      39 64 19 48 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1897.permutations pair_query1131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair1131
        1897 1131 155 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query1131
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 19 48 64
        11 3 9 14 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2632 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 19 64
        144 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 48 39
        144 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4307 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 19 39
        11 3 17 4 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4336 ordered_query1312
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1897_1406 :
    rowColumnCheck integerGrams directData pair1897 1406 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair1406
    1406 pair_query1406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair1406
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair1406
      39 64 25 56 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1897.permutations pair_query1406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair1406
        1897 1406 155 3 7 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query1406
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 56 64
        35 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2638 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 56 25 64
        184 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2669 ordered_query1739
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 25 56 39
        184 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4313 ordered_query3791
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 25 39
        35 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4344 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1897_1671 :
    rowColumnCheck integerGrams directData pair1897 1671 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair1671
    1671 pair_query1671.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair1671
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair1671
      39 64 32 55 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1897.permutations pair_query1671.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair1671
        1897 1671 155 3 7 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query1671
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 32 55 64
        33 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2645 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 55 32 64
        186 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2668 ordered_query2208
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 32 55 39
        186 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4320 ordered_query3724
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 32 39
        33 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4343 ordered_query2183
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1897_1897 :
    rowColumnCheck integerGrams directData pair1897 1897 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair1897
    1897 pair_query1897.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair1897
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair1897
      39 64 39 64 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1897.permutations pair_query1897.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair1897
        1897 1897 155 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query1897
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 64 64
        0 0 39 64 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 64 39 64
        155 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2677 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 64 39
        155 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4327 ordered_query4327
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 39 39
        0 0 64 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4327 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1897_2017 :
    rowColumnCheck integerGrams directData pair1897 2017 = true := by
  apply row_decoded_column integerGrams directData pair1897 pair2017
    2017 pair_query2017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1897 pair2017
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1897 pair2017
      39 64 44 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1897.permutations pair_query2017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1897 pair2017
        1897 2017 155 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1897 pair_query2017
        holo_map155 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 44 59 64
        138 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2657 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 44 64
        17 1 22 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0907 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 59 39
        17 1 37 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 44 39
        138 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4347 ordered_query2987
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1898_0186 :
    rowColumnCheck integerGrams directData pair1898 186 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair0186
    186 pair_query0186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair0186
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair0186
      39 65 2 55 0
      0 0 0 0
      pair_query1898.permutations pair_query0186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair0186
        1898 186 187 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query0186
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 55 65
        1 1 12 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 55 2 65
        186 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2668 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 55 39
        186 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4357 ordered_query3724
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 2 39
        1 1 38 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1522 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1898_1091 :
    rowColumnCheck integerGrams directData pair1898 1091 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair1091
    1091 pair_query1091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair1091
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair1091
      39 65 18 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1898.permutations pair_query1091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair1091
        1898 1091 187 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query1091
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 56 65
        3 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2631 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 56 18 65
        184 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2669 ordered_query1271
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 18 56 39
        184 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4373 ordered_query3791
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 18 39
        3 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1898_1314 :
    rowColumnCheck integerGrams directData pair1898 1314 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair1314
    1314 pair_query1314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair1314
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair1314
      39 65 23 49 0
      0 0 0 0
      pair_query1898.permutations pair_query1314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair1314
        1898 1314 187 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query1314
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 23 49 65
        171 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2636 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 23 65
        16 1 32 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 49 39
        16 1 18 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 23 39
        171 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query1580
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1898_1358 :
    rowColumnCheck integerGrams directData pair1898 1358 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair1358
    1358 pair_query1358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair1358
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair1358
      39 65 24 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1898.permutations pair_query1358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair1358
        1898 1358 187 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query1358
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 24 50 65
        163 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2637 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 24 65
        24 2 26 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2663 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 50 39
        24 2 15 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4379 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 24 39
        163 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4405 ordered_query1647
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1898_1397 :
    rowColumnCheck integerGrams directData pair1898 1397 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair1397
    1397 pair_query1397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair1397
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair1397
      39 65 25 47 0
      0 0 0 0
      pair_query1898.permutations pair_query1397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair1397
        1898 1397 187 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query1397
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 47 65
        35 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2638 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 25 65
        152 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 47 39
        152 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 25 39
        35 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1898_1439 :
    rowColumnCheck integerGrams directData pair1898 1439 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair1439
    1439 pair_query1439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair1439
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair1439
      39 65 26 48 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1898.permutations pair_query1439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair1439
        1898 1439 187 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query1439
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 26 48 65
        43 3 9 14 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2639 ordered_query3281
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 26 65
        144 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 48 39
        144 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 48 26 39
        43 3 17 4 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4403 ordered_query1781
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1898_1670 :
    rowColumnCheck integerGrams directData pair1898 1670 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair1670
    1670 pair_query1670.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair1670
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair1670
      39 65 32 54 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1898.permutations pair_query1670.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair1670
        1898 1670 187 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query1670
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 32 54 65
        33 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2645 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 54 32 65
        154 3 16 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2667 ordered_query2209
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 32 54 39
        154 3 12 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4387 ordered_query3657
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 32 39
        33 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4409 ordered_query2183
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1898_1898 :
    rowColumnCheck integerGrams directData pair1898 1898 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair1898
    1898 pair_query1898.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair1898
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair1898
      39 65 39 65 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1898.permutations pair_query1898.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair1898
        1898 1898 187 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query1898
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 65 65
        0 0 39 65 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 65 39 65
        187 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2678 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 65 39
        187 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4394 ordered_query4394
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 39 39
        0 0 65 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4394 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1898_2039 :
    rowColumnCheck integerGrams directData pair1898 2039 = true := by
  apply row_decoded_column integerGrams directData pair1898 pair2039
    2039 pair_query2039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1898 pair2039
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1898 pair2039
      39 65 45 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1898.permutations pair_query2039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1898 pair2039
        1898 2039 187 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1898 pair_query2039
        holo_map187 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 45 59 65
        170 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2658 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 45 65
        17 1 22 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 59 39
        17 1 38 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 45 39
        170 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4414 ordered_query3054
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1899_0187 :
    rowColumnCheck integerGrams directData pair1899 187 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair0187
    187 pair_query0187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair0187
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair0187
      39 66 2 56 0
      0 0 0 0
      pair_query1899.permutations pair_query0187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair0187
        1899 187 185 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query0187
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 56 66
        1 1 12 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 56 2 66
        184 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2669 ordered_query0200
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 2 56 39
        184 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4424 ordered_query3791
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 2 39
        1 1 39 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1562 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1899_1090 :
    rowColumnCheck integerGrams directData pair1899 1090 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair1090
    1090 pair_query1090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair1090
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair1090
      39 66 18 55 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1899.permutations pair_query1090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair1090
        1899 1090 185 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query1090
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 55 66
        3 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2631 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 55 18 66
        186 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2668 ordered_query1272
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 18 55 39
        186 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4440 ordered_query3724
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 18 39
        3 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4477 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1899_1404 :
    rowColumnCheck integerGrams directData pair1899 1404 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair1404
    1404 pair_query1404.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair1404
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair1404
      39 66 25 54 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1899.permutations pair_query1404.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair1404
        1899 1404 185 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query1404
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 25 54 66
        35 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2638 ordered_query3684
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 54 25 66
        154 3 16 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2667 ordered_query1741
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 25 54 39
        154 3 13 15 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4447 ordered_query3657
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 54 25 39
        35 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4476 ordered_query1714
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1899_1594 :
    rowColumnCheck integerGrams directData pair1899 1594 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair1594
    1594 pair_query1594.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair1594
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair1594
      39 66 30 49 0
      0 0 0 0
      pair_query1899.permutations pair_query1594.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair1594
        1899 1594 185 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query1594
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 30 49 66
        169 3 8 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2643 ordered_query3349
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 30 66
        16 1 32 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 49 39
        16 1 19 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 49 30 39
        169 3 17 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4471 ordered_query2049
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1899_1631 :
    rowColumnCheck integerGrams directData pair1899 1631 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair1631
    1631 pair_query1631.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair1631
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair1631
      39 66 31 50 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1899.permutations pair_query1631.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair1631
        1899 1631 185 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query1631
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 31 50 66
        161 3 9 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2644 ordered_query3416
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 31 66
        24 2 26 7 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2663 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0735 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 50 39
        24 2 16 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4453 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 50 31 39
        161 3 17 4 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4472 ordered_query2116
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1899_1663 :
    rowColumnCheck integerGrams directData pair1899 1663 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair1663
    1663 pair_query1663.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair1663
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair1663
      39 66 32 47 0
      0 0 0 0
      pair_query1899.permutations pair_query1663.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair1663
        1899 1663 185 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query1663
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 32 47 66
        33 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2645 ordered_query3215
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 32 66
        152 2 25 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 47 39
        152 2 16 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4454 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 47 32 39
        33 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4469 ordered_query2183
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1899_1698 :
    rowColumnCheck integerGrams directData pair1899 1698 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair1698
    1698 pair_query1698.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair1698
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair1698
      39 66 33 48 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1899.permutations pair_query1698.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair1698
        1899 1698 185 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query1698
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 33 48 66
        41 3 9 14 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2646 ordered_query3282
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 33 66
        144 2 26 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0735 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 48 39
        144 2 16 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4455 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 48 33 39
        41 3 17 4 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4470 ordered_query2250
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1899_1899 :
    rowColumnCheck integerGrams directData pair1899 1899 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair1899
    1899 pair_query1899.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair1899
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair1899
      39 66 39 66 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1899.permutations pair_query1899.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair1899
        1899 1899 185 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query1899
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 66 66
        0 0 39 66 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 66 39 66
        185 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2679 ordered_query2679
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 39 66 39
        185 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4461 ordered_query4461
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 39 39
        0 0 66 39 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4461 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1899_2060 :
    rowColumnCheck integerGrams directData pair1899 2060 = true := by
  apply row_decoded_column integerGrams directData pair1899 pair2060
    2060 pair_query2060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1899 pair2060
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1899 pair2060
      39 66 46 59 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1899.permutations pair_query2060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1899 pair2060
        1899 2060 185 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1899 pair_query2060
        holo_map185 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 46 59 66
        168 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2659 ordered_query4019
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 46 66
        17 1 22 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0909 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 59 39
        17 1 39 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 59 46 39
        168 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4481 ordered_query3121
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
  · exact scalar056_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
