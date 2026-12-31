/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch008.coefficient_1467_0280
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1467_0280 :
    rowColumnCheck integerGrams directData pair1467 280 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair0280
    280 pair_query0280.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair0280
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair0280
      27 36 4 22 0
      0 0 0 0
      pair_query1467.permutations pair_query0280.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair0280
        1467 280 70 2 12 8 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query0280
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 22 36
        34 1 14 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1813 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 4 36
        100 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1831 ordered_query0304
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 4 22 27
        100 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2416 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 4 27
        34 1 36 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2434 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1467_0516 :
    rowColumnCheck integerGrams directData pair1467 516 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair0516
    516 pair_query0516.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair0516
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair0516
      27 36 8 16 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1467.permutations pair_query0516.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair0516
        1467 516 70 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query0516
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 16 36
        98 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1817 ordered_query1108
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 8 36
        36 2 21 8 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 16 27
        36 2 19 24 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2420 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 16 8 27
        98 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2428 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1467_0575 :
    rowColumnCheck integerGrams directData pair1467 575 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair0575
    575 pair_query0575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair0575
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair0575
      27 36 9 17 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1467.permutations pair_query0575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair0575
        1467 575 70 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query0575
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 9 17 36
        106 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1818 ordered_query1175
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 17 9 36
        44 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1826 ordered_query0639
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 9 17 27
        44 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2421 ordered_query1166
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 17 9 27
        106 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2429 ordered_query0630
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1467_0633 :
    rowColumnCheck integerGrams directData pair1467 633 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair0633
    633 pair_query0633.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair0633
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair0633
      27 36 10 18 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1467.permutations pair_query0633.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair0633
        1467 633 70 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query0633
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 10 18 36
        234 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1819 ordered_query1242
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 18 10 36
        172 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1827 ordered_query0706
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 10 18 27
        172 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2422 ordered_query1233
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 18 10 27
        234 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2430 ordered_query0697
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1467_0690 :
    rowColumnCheck integerGrams directData pair1467 690 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair0690
    690 pair_query0690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair0690
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair0690
      27 36 11 19 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1467.permutations pair_query0690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair0690
        1467 690 70 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query0690
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 11 19 36
        226 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1820 ordered_query1309
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 19 11 36
        164 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1828 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 19 27
        164 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2423 ordered_query1300
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 19 11 27
        226 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2431 ordered_query0764
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1467_0746 :
    rowColumnCheck integerGrams directData pair1467 746 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair0746
    746 pair_query0746.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair0746
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair0746
      27 36 12 20 0
      0 0 0 0
      pair_query1467.permutations pair_query0746.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair0746
        1467 746 70 2 12 9 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query0746
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 20 36
        102 2 18 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1821 ordered_query1376
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 12 36
        32 1 24 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1829 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 20 27
        32 1 16 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2424 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 20 12 27
        102 2 27 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2432 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1467_1300 :
    rowColumnCheck integerGrams directData pair1467 1300 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair1300
    1300 pair_query1300.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair1300
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair1300
      27 36 23 35 0
      0 0 0 0
      pair_query1467.permutations pair_query1300.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair1300
        1467 1300 70 2 12 10 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query1300
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 35 36
        4 1 15 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 35 23 36
        66 2 23 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1844 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 35 27
        66 2 25 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2435 ordered_query2372
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 23 27
        4 1 36 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2447 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1467_1467 :
    rowColumnCheck integerGrams directData pair1467 1467 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair1467
    1467 pair_query1467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair1467
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair1467
      27 36 27 36 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1467.permutations pair_query1467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair1467
        1467 1467 70 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query1467
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 36 36
        0 0 27 36 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1845 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 36 27 36
        70 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1845 ordered_query1845
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 27 36 27
        70 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2439 ordered_query2439
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 27 27
        0 0 36 27 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2439 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1467_1500 :
    rowColumnCheck integerGrams directData pair1467 1500 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair1500
    1500 pair_query1500.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair1500
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair1500
      27 36 28 30 0
      0 0 0 0
      pair_query1467.permutations pair_query1500.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair1500
        1467 1500 70 2 12 11 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query1500
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 30 36
        64 1 35 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1837 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 28 36
        6 2 21 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 30 27
        6 2 27 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2440 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 28 27
        64 1 16 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2442 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0665 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1467_1542 :
    rowColumnCheck integerGrams directData pair1467 1542 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair1542
    1542 pair_query1542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair1542
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair1542
      27 36 29 34 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1467.permutations pair_query1542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair1542
        1467 1542 70 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query1542
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 34 36
        68 1 25 26 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1838 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 29 36
        2 1 24 26 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1843 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0986 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 34 27
        2 1 36 34 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2441 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 29 27
        68 1 36 35 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2446 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1475 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1467_1955 :
    rowColumnCheck integerGrams directData pair1467 1955 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair1955
    1955 pair_query1955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair1955
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair1955
      27 36 42 44 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1467.permutations pair_query1955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair1955
        1467 1955 70 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query1955
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 42 44 36
        99 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1851 ordered_query2984
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 44 42 36
        37 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1853 ordered_query2850
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 42 44 27
        37 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2454 ordered_query2975
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 44 42 27
        99 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2456 ordered_query2841
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1467_2160 :
    rowColumnCheck integerGrams directData pair1467 2160 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair2160
    2160 pair_query2160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair2160
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair2160
      27 36 52 54 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1467.permutations pair_query2160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair2160
        1467 2160 70 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query2160
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 52 54 36
        115 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1861 ordered_query3654
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 54 52 36
        53 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1863 ordered_query3520
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 52 54 27
        53 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2464 ordered_query3645
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 54 52 27
        115 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2466 ordered_query3511
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1467_2265 :
    rowColumnCheck integerGrams directData pair1467 2265 = true := by
  apply row_decoded_column integerGrams directData pair1467 pair2265
    2265 pair_query2265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1467 pair2265
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1467 pair2265
      27 36 62 64 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1467.permutations pair_query2265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1467 pair2265
        1467 2265 70 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1467 pair_query2265
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 62 64 36
        114 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1871 ordered_query4324
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 64 62 36
        52 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1873 ordered_query4190
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 62 64 27
        52 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2474 ordered_query4315
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 64 62 27
        114 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2476 ordered_query4181
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1468_0303 :
    rowColumnCheck integerGrams directData pair1468 303 = true := by
  apply row_decoded_column integerGrams directData pair1468 pair0303
    303 pair_query0303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1468 pair0303
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1468 pair0303
      27 37 4 45 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1468.permutations pair_query0303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1468 pair0303
        1468 303 39 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1468 pair_query0303
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 45 37
        34 1 14 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1813 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 45 4 37
        5 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1854 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 45 27
        5 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query3042
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 4 27
        34 1 7 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0284 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1468_1176 :
    rowColumnCheck integerGrams directData pair1468 1176 = true := by
  apply row_decoded_column integerGrams directData pair1468 pair1176
    1176 pair_query1176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1468 pair1176
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1468 pair1176
      27 37 20 46 0
      0 0 0 0
      pair_query1468.permutations pair_query1176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1468 pair1176
        1468 1176 39 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1468 pair_query1176
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 46 37
        32 1 24 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1829 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0977 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 46 20 37
        7 3 5 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1855 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 46 27
        7 3 7 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query3109
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 20 27
        32 1 7 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1468_1306 :
    rowColumnCheck integerGrams directData pair1468 1306 = true := by
  apply row_decoded_column integerGrams directData pair1468 pair1306
    1306 pair_query1306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1468 pair1306
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1468 pair1306
      27 37 23 41 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1468.permutations pair_query1306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1468 pair1306
        1468 1306 39 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1468 pair_query1306
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 41 37
        4 1 15 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1832 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 41 23 37
        35 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1850 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 41 27
        35 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query2774
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 23 27
        4 1 7 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0285 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1468_1468 :
    rowColumnCheck integerGrams directData pair1468 1468 = true := by
  apply row_decoded_column integerGrams directData pair1468 pair1468
    1468 pair_query1468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1468 pair1468
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1468 pair1468
      27 37 27 37 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1468.permutations pair_query1468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1468 pair1468
        1468 1468 39 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1468 pair_query1468
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 37 37
        0 0 27 37 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1836 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1846 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 37 27 37
        39 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1846 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 37 27
        39 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2506 ordered_query2506
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 27 27
        0 0 37 27 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2506 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1468_1513 :
    rowColumnCheck integerGrams directData pair1468 1513 = true := by
  apply row_decoded_column integerGrams directData pair1468 pair1513
    1513 pair_query1513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1468 pair1513
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1468 pair1513
      27 37 28 43 0
      0 0 0 0
      pair_query1468.permutations pair_query1513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1468 pair1513
        1468 1513 39 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1468 pair_query1513
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 43 37
        64 1 35 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1837 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 43 28 37
        103 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1852 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 43 27
        103 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query2908
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 28 27
        64 1 7 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0305 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1468_1550 :
    rowColumnCheck integerGrams directData pair1468 1550 = true := by
  apply row_decoded_column integerGrams directData pair1468 pair1550
    1550 pair_query1550.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1468 pair1550
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1468 pair1550
      27 37 29 42 0
      0 0 0 0
      pair_query1468.permutations pair_query1550.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1468 pair1550
        1468 1550 39 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1468 pair_query1550
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 42 37
        68 1 25 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 42 29 37
        99 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1851 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 42 27
        99 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query2841
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 29 27
        68 1 7 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0315 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
