/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch014
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch014.coefficient_1482_0992
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1482_0992 :
    rowColumnCheck integerGrams directData pair1482 992 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair0992
    992 pair_query0992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair0992
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair0992
      27 51 16 56 0
      0 0 0 0
      pair_query1482.permutations pair_query0992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair0992
        1482 992 51 2 5 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query0992
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 56 51
        36 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query3803
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 56 16 51
        23 3 5 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1865 ordered_query1123
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 16 56 27
        23 3 8 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3433 ordered_query3779
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 56 16 27
        36 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3473 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1482_1312 :
    rowColumnCheck integerGrams directData pair1482 1312 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1312
    1312 pair_query1312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1312
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1312
      27 51 23 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1482.permutations pair_query1312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1312
        1482 1312 51 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1312
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 47 51
        4 1 15 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 47 23 51
        55 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1856 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 47 27
        55 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3440 ordered_query3176
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 23 27
        4 1 18 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3464 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0725 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1482_1356 :
    rowColumnCheck integerGrams directData pair1482 1356 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1356
    1356 pair_query1356.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1356
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1356
      27 51 24 48 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1482.permutations pair_query1356.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1356
        1482 1356 51 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1356
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 48 51
        12 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1833 ordered_query3267
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 48 24 51
        63 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1857 ordered_query1659
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 24 48 27
        63 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3441 ordered_query3243
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 48 24 27
        12 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3465 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1482_1399 :
    rowColumnCheck integerGrams directData pair1482 1399 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1399
    1399 pair_query1399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1399
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1399
      27 51 25 49 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1482.permutations pair_query1399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1399
        1482 1399 51 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1399
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 49 51
        140 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1834 ordered_query3334
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 49 25 51
        191 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1858 ordered_query1726
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 25 49 27
        191 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3442 ordered_query3310
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 49 25 27
        140 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3466 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1482_1441 :
    rowColumnCheck integerGrams directData pair1482 1441 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1441
    1441 pair_query1441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1441
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1441
      27 51 26 50 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1482.permutations pair_query1441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1441
        1482 1441 51 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1441
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 50 51
        132 2 12 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1835 ordered_query3401
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 50 26 51
        183 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1859 ordered_query1793
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 26 50 27
        183 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3443 ordered_query3377
        mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 50 26 27
        132 2 15 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3467 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0423 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1482_1482 :
    rowColumnCheck integerGrams directData pair1482 1482 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1482
    1482 pair_query1482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1482
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1482
      27 51 27 51 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1482.permutations pair_query1482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1482
        1482 1482 51 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1482
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 51 51
        0 0 27 51 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1860 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 51 27 51
        51 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1860 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 51 27
        51 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query3444
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 27 27
        0 0 51 27 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3444 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1482_1522 :
    rowColumnCheck integerGrams directData pair1482 1522 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1522
    1522 pair_query1522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1522
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1522
      27 51 28 52 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1482.permutations pair_query1522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1522
        1482 1522 51 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1522
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 52 51
        64 1 35 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1837 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 52 28 51
        115 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1861 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 52 27
        115 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3445 ordered_query3511
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 28 27
        64 1 38 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3469 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1545 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1482_1561 :
    rowColumnCheck integerGrams directData pair1482 1561 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1561
    1561 pair_query1561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1561
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1561
      27 51 29 53 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1482.permutations pair_query1561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1561
        1482 1561 51 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1561
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 53 51
        68 1 25 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1838 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 53 29 51
        119 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1862 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 53 27
        119 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3446 ordered_query3578
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 29 27
        68 1 28 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3470 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1155 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1482_1599 :
    rowColumnCheck integerGrams directData pair1482 1599 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1599
    1599 pair_query1599.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1599
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1599
      27 51 30 54 0
      0 0 0 0
      pair_query1482.permutations pair_query1599.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1599
        1482 1599 51 2 5 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1599
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 54 51
        6 2 21 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 54 30 51
        53 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1863 ordered_query2061
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 30 54 27
        53 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3447 ordered_query3645
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 30 27
        6 2 6 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3471 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1482_1841 :
    rowColumnCheck integerGrams directData pair1482 1841 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair1841
    1841 pair_query1841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair1841
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair1841
      27 51 37 65 0
      0 0 0 0
      pair_query1482.permutations pair_query1841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair1841
        1482 1841 51 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query1841
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 37 65 51
        39 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1846 ordered_query4406
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 65 37 51
        20 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1874 ordered_query2530
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 37 65 27
        20 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3454 ordered_query4382
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 65 37 27
        39 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3482 ordered_query2506
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1482_2024 :
    rowColumnCheck integerGrams directData pair1482 2024 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair2024
    2024 pair_query2024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair2024
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair2024
      27 51 44 66 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1482.permutations pair_query2024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair2024
        1482 2024 51 2 5 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query2024
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 44 66 51
        37 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1853 ordered_query4473
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 66 44 51
        22 3 5 17 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1875 ordered_query2999
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 44 66 27
        22 3 14 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3461 ordered_query4449
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 66 44 27
        37 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3483 ordered_query2975
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1482_2037 :
    rowColumnCheck integerGrams directData pair1482 2037 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair2037
    2037 pair_query2037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair2037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair2037
      27 51 45 57 0
      0 0 0 0
      pair_query1482.permutations pair_query2037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair2037
        1482 2037 51 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query2037
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 45 57 51
        5 2 6 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1854 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 57 45 51
        54 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1866 ordered_query3066
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 45 57 27
        54 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3462 ordered_query3846
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 45 27
        5 2 21 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3474 ordered_query3042
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1482_2065 :
    rowColumnCheck integerGrams directData pair1482 2065 = true := by
  apply row_decoded_column integerGrams directData pair1482 pair2065
    2065 pair_query2065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1482 pair2065
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1482 pair2065
      27 51 46 64 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1482.permutations pair_query2065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1482 pair2065
        1482 2065 51 2 5 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1482 pair_query2065
        holo_map051 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 46 64 51
        7 3 5 17 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1855 ordered_query4339
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 64 46 51
        52 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1873 ordered_query3133
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 46 64 27
        52 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3463 ordered_query4315
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 64 46 27
        7 3 14 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3481 ordered_query3109
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1483_0781 :
    rowColumnCheck integerGrams directData pair1483 781 = true := by
  apply row_decoded_column integerGrams directData pair1483 pair0781
    781 pair_query0781.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1483 pair0781
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1483 pair0781
      27 52 12 55 0
      0 0 0 0
      pair_query1483.permutations pair_query0781.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1483 pair0781
        1483 781 115 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1483 pair_query0781
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 55 52
        102 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1821 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 55 12 52
        21 2 6 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1864 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 55 27
        21 2 18 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query3712
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 12 27
        102 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3539 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1483_1277 :
    rowColumnCheck integerGrams directData pair1483 1277 = true := by
  apply row_decoded_column integerGrams directData pair1483 pair1277
    1277 pair_query1277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1483 pair1277
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1483 pair1277
      27 52 22 56 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1483.permutations pair_query1277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1483 pair1277
        1483 1277 115 3 4 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1483 pair_query1277
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 56 52
        100 2 22 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1831 ordered_query3804
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 56 22 52
        23 3 5 4 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1865 ordered_query1526
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 22 56 27
        23 3 9 13 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3506 ordered_query3779
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 56 22 27
        100 2 6 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3540 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0195 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1483_1318 :
    rowColumnCheck integerGrams directData pair1483 1318 = true := by
  apply row_decoded_column integerGrams directData pair1483 pair1318
    1318 pair_query1318.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1483 pair1318
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1483 pair1318
      27 52 23 53 0
      0 0 0 0
      pair_query1483.permutations pair_query1318.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1483 pair1318
        1483 1318 115 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1483 pair_query1318
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 53 52
        4 1 15 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 53 23 52
        119 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1862 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 53 27
        119 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3507 ordered_query3578
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 23 27
        4 1 28 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1125 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1483_1483 :
    rowColumnCheck integerGrams directData pair1483 1483 = true := by
  apply row_decoded_column integerGrams directData pair1483 pair1483
    1483 pair_query1483.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1483 pair1483
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1483 pair1483
      27 52 27 52 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1483.permutations pair_query1483.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1483 pair1483
        1483 1483 115 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1483 pair_query1483
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 52 52
        0 0 27 52 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 52 27 52
        115 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1861 ordered_query1861
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 27 52 27
        115 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3511 ordered_query3511
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 27 27
        0 0 52 27 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3511 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1483_1521 :
    rowColumnCheck integerGrams directData pair1483 1521 = true := by
  apply row_decoded_column integerGrams directData pair1483 pair1521
    1521 pair_query1521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1483 pair1521
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1483 pair1521
      27 52 28 51 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1483.permutations pair_query1521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1483 pair1521
        1483 1521 115 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1483 pair_query1521
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 51 52
        64 1 35 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1837 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 51 28 52
        51 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1860 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 51 27
        51 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3512 ordered_query3444
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 28 27
        64 1 28 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1145 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1483_1555 :
    rowColumnCheck integerGrams directData pair1483 1555 = true := by
  apply row_decoded_column integerGrams directData pair1483 pair1555
    1555 pair_query1555.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1483 pair1555
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1483 pair1555
      27 52 29 47 0
      0 0 0 0
      pair_query1483.permutations pair_query1555.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1483 pair1555
        1483 1555 115 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1483 pair_query1555
        holo_map115 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 47 52
        68 1 25 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 47 29 52
        55 3 2 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1856 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 47 27
        55 3 9 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query3176
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 29 27
        68 1 18 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0755 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
