/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch011.coefficient_0336_0580
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0336_0580 :
    rowColumnCheck integerGrams directData pair0336 580 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0580
    580 pair_query0580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0580
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0580
      5 16 9 22 0
      0 0 0 0
      pair_query0336.permutations pair_query0580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0580
        336 580 14 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0580
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 22 16
        64 1 31 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 9 16
        78 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0619
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 9 22 5
        78 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1081 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 9 5
        64 1 4 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0336_0801 :
    rowColumnCheck integerGrams directData pair0336 801 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0801
    801 pair_query0801.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0801
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0801
      5 16 13 21 0
      0 0 0 0
      pair_query0336.permutations pair_query0801.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0801
        336 801 14 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0801
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 21 16
        68 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 13 16
        74 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query0887
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 13 21 5
        74 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1085 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 13 5
        68 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0336_1342 :
    rowColumnCheck integerGrams directData pair0336 1342 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair1342
    1342 pair_query1342.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair1342
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair1342
      5 16 24 34 0
      0 0 0 0
      pair_query0336.permutations pair_query1342.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair1342
        336 1342 14 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query1342
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 34 16
        38 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 24 16
        40 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 34 5
        40 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 24 5
        38 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0336_1462 :
    rowColumnCheck integerGrams directData pair0336 1462 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair1462
    1462 pair_query1462.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair1462
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair1462
      5 16 27 31 0
      0 0 0 0
      pair_query0336.permutations pair_query1462.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair1462
        336 1462 14 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query1462
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 31 16
        42 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 27 16
        36 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 31 5
        36 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 27 5
        42 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_0020 :
    rowColumnCheck integerGrams directData pair0337 20 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0020
    20 pair_query0020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0020
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0020
      5 17 0 20 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0337.permutations pair_query0020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0020
        337 20 6 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0020
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 20 17
        12 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query1357
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 0 17
        10 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0017
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 0 20 5
        10 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1139 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 20 0 5
        12 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1159 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0337_0274 :
    rowColumnCheck integerGrams directData pair0337 274 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0274
    274 pair_query0274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0274
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0274
      5 17 4 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0337.permutations pair_query0274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0274
        337 274 6 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0274
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 16 17
        8 1 11 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 4 17
        14 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0351 ordered_query0285
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 4 16 5
        14 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1143 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 4 5
        8 1 14 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0561 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0337_0337 :
    rowColumnCheck integerGrams directData pair0337 337 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0337
    337 pair_query0337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0337
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0337
      5 17 5 17 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0337.permutations pair_query0337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0337
        337 337 6 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0337
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 17 17
        0 0 5 17 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 5 17
        6 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 17 5
        6 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1144 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 5 5
        0 0 17 5 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1144 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0337_0399 :
    rowColumnCheck integerGrams directData pair0337 399 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0399
    399 pair_query0399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0399
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0399
      5 17 6 18 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0337.permutations pair_query0399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0399
        337 399 6 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0399
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 18 17
        128 1 31 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 6 17
        134 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0353 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 18 5
        134 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1145 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 6 5
        128 1 34 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1157 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1381 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0337_0460 :
    rowColumnCheck integerGrams directData pair0337 460 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0460
    460 pair_query0460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0460
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0460
      5 17 7 19 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0337.permutations pair_query0460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0460
        337 460 6 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0460
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 19 17
        136 1 21 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0874 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 7 17
        142 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0354 ordered_query0486
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 7 19 5
        142 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1146 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 7 5
        136 1 24 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0991 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0337_0522 :
    rowColumnCheck integerGrams directData pair0337 522 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0522
    522 pair_query0522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0522
      5 17 8 22 0
      0 0 0 0
      pair_query0337.permutations pair_query0522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0522
        337 522 6 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0522
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 22 17
        72 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 8 17
        78 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0553
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 8 22 5
        78 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1147 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 8 5
        72 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_0747 :
    rowColumnCheck integerGrams directData pair0337 747 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0747
    747 pair_query0747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0747
      5 17 12 21 0
      0 0 0 0
      pair_query0337.permutations pair_query0747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0747
        337 747 6 2 2 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0747
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 21 17
        76 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 12 17
        74 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query0821
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 12 21 5
        74 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1151 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 12 5
        76 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1160 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_1299 :
    rowColumnCheck integerGrams directData pair0337 1299 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1299
    1299 pair_query1299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1299
      5 17 23 34 0
      0 0 0 0
      pair_query0337.permutations pair_query1299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1299
        337 1299 6 2 2 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1299
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 34 17
        46 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query2295
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 23 17
        40 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 34 5
        40 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1162 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 34 23 5
        46 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1173 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_1461 :
    rowColumnCheck integerGrams directData pair0337 1461 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1461
    1461 pair_query1461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1461
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1461
      5 17 27 30 0
      0 0 0 0
      pair_query0337.permutations pair_query1461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1461
        337 1461 6 2 2 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1461
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 30 17
        42 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 27 17
        44 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query1826
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 27 30 5
        44 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1166 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 27 5
        42 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_1506 :
    rowColumnCheck integerGrams directData pair0337 1506 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1506
    1506 pair_query1506.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1506
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1506
      5 17 28 36 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0337.permutations pair_query1506.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1506
        337 1506 6 2 2 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1506
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 36 17
        106 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0363 ordered_query2429
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 28 17
        108 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0371 ordered_query1893
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 28 36 5
        108 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1167 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 36 28 5
        106 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1175 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0337_1543 :
    rowColumnCheck integerGrams directData pair0337 1543 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1543
    1543 pair_query1543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1543
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1543
      5 17 29 35 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0337.permutations pair_query1543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1543
        337 1543 6 2 2 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1543
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 35 17
        110 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query2362
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 29 17
        104 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0370 ordered_query1960
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 29 35 5
        104 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1168 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 35 29 5
        110 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1174 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0337_1930 :
    rowColumnCheck integerGrams directData pair0337 1930 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1930
    1930 pair_query1930.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1930
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1930
      5 17 41 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0337.permutations pair_query1930.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1930
        337 1930 6 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1930
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 44 17
        9 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0376 ordered_query2965
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 44 41 17
        15 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0379 ordered_query2764
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 41 44 5
        15 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1180 ordered_query2953
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 44 41 5
        9 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1183 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0337_2145 :
    rowColumnCheck integerGrams directData pair0337 2145 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair2145
    2145 pair_query2145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair2145
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair2145
      5 17 51 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0337.permutations pair_query2145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair2145
        337 2145 6 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query2145
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 54 17
        25 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query3635
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 54 51 17
        31 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0389 ordered_query3434
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 51 54 5
        31 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1190 ordered_query3623
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 54 51 5
        25 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1193 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0337_2260 :
    rowColumnCheck integerGrams directData pair0337 2260 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair2260
    2260 pair_query2260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair2260
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair2260
      5 17 61 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0337.permutations pair_query2260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair2260
        337 2260 6 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query2260
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 64 17
        24 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4305
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 64 61 17
        30 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0399 ordered_query4104
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 61 64 5
        30 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1200 ordered_query4293
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 64 61 5
        24 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1203 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0338_0215 :
    rowColumnCheck integerGrams directData pair0338 215 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair0215
    215 pair_query0215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0215
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair0215
      5 18 3 20 0
      0 0 0 0
      pair_query0338.permutations pair_query0215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair0215
        338 215 134 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0215
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 20 18
        140 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 3 18
        10 2 2 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 20 5
        10 2 18 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 3 5
        140 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
