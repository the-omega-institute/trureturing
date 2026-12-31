/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch011.coefficient_0210_0266
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0210_0266 :
    rowColumnCheck integerGrams directData pair0210 266 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair0266
    266 pair_query0266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0266
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair0266
      3 15 4 8 0
      0 0 0 0
      pair_query0210.permutations pair_query0266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair0266
        210 266 64 1 3 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0266
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 8 15
        132 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 4 15
        196 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 8 3
        196 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 4 3
        132 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1013 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_0329 :
    rowColumnCheck integerGrams directData pair0210 329 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0329
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair0329
      3 15 5 9 0
      0 0 0 0
      pair_query0210.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair0329
        210 329 64 1 3 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 9 15
        140 2 9 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 5 15
        204 2 9 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 9 3
        204 2 27 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1010 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 5 3
        140 2 27 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_0391 :
    rowColumnCheck integerGrams directData pair0210 391 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0391
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair0391
      3 15 6 10 0
      0 0 0 0
      pair_query0210.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair0391
        210 391 64 1 3 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 10 15
        12 2 9 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0207 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 6 15
        76 2 9 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 10 3
        76 2 27 18 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 6 3
        12 2 27 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1015 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_0452 :
    rowColumnCheck integerGrams directData pair0210 452 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0452
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair0452
      3 15 7 11 0
      0 0 0 0
      pair_query0210.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair0452
        210 452 64 1 3 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 11 15
        4 1 3 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 7 15
        68 1 3 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 11 3
        68 1 33 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 7 3
        4 1 33 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_0958 :
    rowColumnCheck integerGrams directData pair0210 958 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair0958
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair0958
      3 15 16 22 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0210.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair0958
        210 958 64 1 3 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 22 15
        130 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query1489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 16 15
        194 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0223 ordered_query1087
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 16 22 3
        194 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1021 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 22 16 3
        130 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1027 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0210_1151 :
    rowColumnCheck integerGrams directData pair0210 1151 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1151
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair1151
      3 15 20 21 0
      0 0 0 0
      pair_query0210.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair1151
        210 1151 64 1 3 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 20 21 15
        134 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0221 ordered_query1422
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 21 20 15
        198 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0222 ordered_query1355
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 20 21 3
        198 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1025 ordered_query1410
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 21 20 3
        134 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1026 ordered_query1343
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_1294 :
    rowColumnCheck integerGrams directData pair0210 1294 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1294
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair1294
      3 15 23 29 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0210.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair1294
        210 1294 64 1 3 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 29 15
        162 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 29 23 15
        226 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0230 ordered_query1556
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 23 29 3
        226 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1028 ordered_query1946
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 23 3
        162 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1034 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0210_1459 :
    rowColumnCheck integerGrams directData pair0210 1459 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1459
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair1459
      3 15 27 28 0
      0 0 0 0
      pair_query0210.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair1459
        210 1459 64 1 3 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 27 28 15
        166 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0228 ordered_query1891
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 28 27 15
        230 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0229 ordered_query1824
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 27 28 3
        230 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1032 ordered_query1879
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 28 27 3
        166 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1033 ordered_query1812
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_1581 :
    rowColumnCheck integerGrams directData pair0210 1581 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1581
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair1581
      3 15 30 36 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0210.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair1581
        210 1581 64 1 3 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 36 15
        160 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query2427
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 36 30 15
        224 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0237 ordered_query2025
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 30 36 3
        224 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1035 ordered_query2415
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 36 30 3
        160 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1041 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0210_1718 :
    rowColumnCheck integerGrams directData pair0210 1718 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1718
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair1718
      3 15 34 35 0
      0 0 0 0
      pair_query0210.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair1718
        210 1718 64 1 3 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 34 35 15
        164 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0235 ordered_query2360
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 35 34 15
        228 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0236 ordered_query2293
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 34 35 3
        228 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1039 ordered_query2348
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 35 34 3
        164 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1040 ordered_query2281
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_1819 :
    rowColumnCheck integerGrams directData pair0210 1819 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1819
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair1819
      3 15 37 43 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0210.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair1819
        210 1819 64 1 3 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 43 15
        129 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 37 15
        193 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0244 ordered_query2494
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 37 43 3
        193 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1042 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 37 3
        129 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1048 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0210_1928 :
    rowColumnCheck integerGrams directData pair0210 1928 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair1928
    1928 pair_query1928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair1928
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair1928
      3 15 41 42 0
      0 0 0 0
      pair_query0210.permutations pair_query1928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair1928
        210 1928 64 1 3 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query1928
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 41 42 15
        133 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0242 ordered_query2829
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 41 15
        197 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0243 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 42 3
        197 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1046 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 42 41 3
        133 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1047 ordered_query2750
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_2074 :
    rowColumnCheck integerGrams directData pair0210 2074 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair2074
    2074 pair_query2074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair2074
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair2074
      3 15 47 53 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0210.permutations pair_query2074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair2074
        210 2074 64 1 3 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query2074
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 53 15
        145 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query3566
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 47 15
        209 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query3164
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 47 53 3
        209 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1052 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 53 47 3
        145 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1058 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0210_2143 :
    rowColumnCheck integerGrams directData pair0210 2143 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair2143
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair2143
      3 15 51 52 0
      0 0 0 0
      pair_query0210.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair2143
        210 2143 64 1 3 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 51 52 15
        149 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0252 ordered_query3499
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 52 51 15
        213 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0253 ordered_query3432
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 51 52 3
        213 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1056 ordered_query3487
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 52 51 3
        149 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1057 ordered_query3420
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0210_2229 :
    rowColumnCheck integerGrams directData pair0210 2229 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair2229
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair2229
      3 15 57 63 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0210.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair2229
        210 2229 64 1 3 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 57 63 15
        144 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0258 ordered_query4236
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 57 15
        208 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query3834
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 57 63 3
        208 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1062 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 63 57 3
        144 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1068 ordered_query3822
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0210_2258 :
    rowColumnCheck integerGrams directData pair0210 2258 = true := by
  apply row_decoded_column integerGrams directData pair0210 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0210 pair2258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0210 pair2258
      3 15 61 62 0
      0 0 0 0
      pair_query0210.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0210 pair2258
        210 2258 64 1 3 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0210 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 61 62 15
        148 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0262 ordered_query4169
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 62 61 15
        212 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0263 ordered_query4102
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 61 62 3
        212 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1066 ordered_query4157
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 62 61 3
        148 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1067 ordered_query4090
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0211_0019 :
    rowColumnCheck integerGrams directData pair0211 19 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair0019
    19 pair_query0019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0019
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair0019
      3 16 0 19 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0211.permutations pair_query0019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair0019
        211 19 130 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0019
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 19 16
        128 1 10 14 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0201 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 0 16
        2 1 3 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0220 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 19 3
        2 1 10 13 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query1072 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 0 3
        128 1 4 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query1091 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0160 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0211_0084 :
    rowColumnCheck integerGrams directData pair0211 84 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair0084
    84 pair_query0084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0084
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair0084
      3 16 1 18 0
      0 0 0 0
      pair_query0211.permutations pair_query0084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair0084
        211 84 130 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0084
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 18 16
        136 1 30 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 1 16
        10 2 9 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 18 3
        10 2 10 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 1 3
        136 1 4 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0211_0148 :
    rowColumnCheck integerGrams directData pair0211 148 = true := by
  apply row_decoded_column integerGrams directData pair0211 pair0148
    148 pair_query0148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0211 pair0148
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0211 pair0148
      3 16 2 17 0
      0 0 0 0
      pair_query0211.permutations pair_query0148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0211 pair0148
        211 148 130 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0211 pair_query0148
        holo_map130 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 17 16
        8 1 30 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 2 16
        138 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 17 3
        138 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1074 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 2 3
        8 1 4 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
