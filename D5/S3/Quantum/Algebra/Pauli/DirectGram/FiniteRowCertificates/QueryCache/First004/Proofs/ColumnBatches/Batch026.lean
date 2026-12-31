/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch026
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch026.coefficient_0295_0768
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0295_0768 :
    rowColumnCheck integerGrams directData pair0295 768 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair0768
    768 pair_query0768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0768
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair0768
      4 37 12 42 0
      0 0 0 0
      pair_query0295.permutations pair_query0768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair0768
        295 768 5 2 1 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0768
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 42 37
        68 1 20 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 12 37
        65 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 42 4
        65 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 12 4
        68 1 7 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0310 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0295_1174 :
    rowColumnCheck integerGrams directData pair0295 1174 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair1174
    1174 pair_query1174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1174
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair1174
      4 37 20 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query1174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair1174
        295 1174 5 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query1174
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 44 37
        2 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 20 37
        7 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0312 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 44 4
        7 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2499 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 20 4
        2 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0295_1476 :
    rowColumnCheck integerGrams directData pair0295 1476 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair1476
    1476 pair_query1476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1476
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair1476
      4 37 27 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query1476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair1476
        295 1476 5 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query1476
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 45 37
        34 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 27 37
        39 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0313 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 45 4
        39 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2506 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 27 4
        34 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0295_1729 :
    rowColumnCheck integerGrams directData pair0295 1729 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair1729
    1729 pair_query1729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1729
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair1729
      4 37 34 46 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query1729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair1729
        295 1729 5 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query1729
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 46 37
        32 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 34 37
        37 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 46 4
        37 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2513 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 34 4
        32 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0295_2082 :
    rowColumnCheck integerGrams directData pair0295 2082 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair2082
    2082 pair_query2082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair2082
      4 37 47 61 0
      0 0 0 0
      pair_query0295.permutations pair_query2082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair2082
        295 2082 5 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2082
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 61 37
        21 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 47 37
        16 1 4 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 61 4
        16 1 30 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 47 4
        21 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0295_2148 :
    rowColumnCheck integerGrams directData pair0295 2148 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair2148
    2148 pair_query2148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2148
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair2148
      4 37 51 57 0
      0 0 0 0
      pair_query0295.permutations pair_query2148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair2148
        295 2148 5 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2148
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 57 37
        17 1 4 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 51 37
        20 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 57 4
        20 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 51 4
        17 1 20 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0295_2169 :
    rowColumnCheck integerGrams directData pair0295 2169 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair2169
    2169 pair_query2169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2169
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair2169
      4 37 52 63 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0295.permutations pair_query2169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair2169
        295 2169 5 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2169
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 63 37
        81 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0320 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 52 37
        84 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0331 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 63 4
        84 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2531 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 52 4
        81 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2542 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0295_2182 :
    rowColumnCheck integerGrams directData pair0295 2182 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair2182
    2182 pair_query2182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2182
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair2182
      4 37 53 62 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0295.permutations pair_query2182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair2182
        295 2182 5 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2182
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 62 37
        85 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 53 37
        80 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 62 4
        80 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 53 4
        85 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0296_0107 :
    rowColumnCheck integerGrams directData pair0296 107 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0107
    107 pair_query0107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0107
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0107
      4 38 1 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0296.permutations pair_query0107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0107
        296 107 13 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0107
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 41 38
        12 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query2785
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 1 38
        1 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 41 4
        1 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2547 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 41 1 4
        12 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2587 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0296_0296 :
    rowColumnCheck integerGrams directData pair0296 296 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0296
    296 pair_query0296.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0296
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0296
      4 38 4 38 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0296.permutations pair_query0296.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0296
        296 296 13 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0296
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 38 38
        0 0 4 38 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 4 38
        13 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 38 4
        13 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2550 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 4 4
        0 0 38 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2584 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2550 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0296_0357 :
    rowColumnCheck integerGrams directData pair0296 357 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0357
    357 pair_query0357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0357
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0357
      4 38 5 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0296.permutations pair_query0357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0357
        296 357 13 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0357
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 37 38
        8 1 1 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 5 38
        5 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 37 4
        5 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2551 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 5 4
        8 1 17 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2583 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0691 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0296_0421 :
    rowColumnCheck integerGrams directData pair0296 421 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0421
    421 pair_query0421.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0421
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0421
      4 38 6 40 0
      0 0 0 0
      pair_query0296.permutations pair_query0421.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0421
        296 421 13 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0421
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 40 38
        136 1 1 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 6 38
        133 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 40 4
        133 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2552 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 6 4
        136 1 27 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1091 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_0480 :
    rowColumnCheck integerGrams directData pair0296 480 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0480
    480 pair_query0480.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0480
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0480
      4 38 7 39 0
      0 0 0 0
      pair_query0296.permutations pair_query0480.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0480
        296 480 13 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0480
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 39 38
        128 1 1 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 7 38
        141 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 39 4
        141 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 7 4
        128 1 37 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1491 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_0601 :
    rowColumnCheck integerGrams directData pair0296 601 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0601
    601 pair_query0601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0601
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0601
      4 38 9 43 0
      0 0 0 0
      pair_query0296.permutations pair_query0601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0601
        296 601 13 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0601
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 43 38
        72 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query2919
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 9 38
        69 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 43 4
        69 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2555 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 43 9 4
        72 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2589 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_0822 :
    rowColumnCheck integerGrams directData pair0296 822 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0822
    822 pair_query0822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0822
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0822
      4 38 13 42 0
      0 0 0 0
      pair_query0296.permutations pair_query0822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0822
        296 822 13 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0822
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 42 38
        76 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 13 38
        65 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 42 4
        65 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2559 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 13 4
        76 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2588 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_2101 :
    rowColumnCheck integerGrams directData pair0296 2101 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair2101
    2101 pair_query2101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair2101
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair2101
      4 38 48 61 0
      0 0 0 0
      pair_query0296.permutations pair_query2101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair2101
        296 2101 13 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query2101
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 61 38
        29 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query4125
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 48 38
        16 1 4 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 61 4
        16 1 31 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2594 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 61 48 4
        29 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2607 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_2149 :
    rowColumnCheck integerGrams directData pair0296 2149 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair2149
    2149 pair_query2149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair2149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair2149
      4 38 51 58 0
      0 0 0 0
      pair_query0296.permutations pair_query2149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair2149
        296 2149 13 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query2149
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 58 38
        17 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 51 38
        28 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query3455
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 51 58 4
        28 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2597 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 51 4
        17 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2604 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0297_0172 :
    rowColumnCheck integerGrams directData pair0297 172 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0172
    172 pair_query0172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0172
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0172
      4 39 2 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0297.permutations pair_query0172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0172
        297 172 141 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0172
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 41 39
        140 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 2 39
        1 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 41 4
        1 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2615 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 2 4
        140 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2654 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0297_0297 :
    rowColumnCheck integerGrams directData pair0297 297 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0297
    297 pair_query0297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0297
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0297
      4 39 4 39 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0297.permutations pair_query0297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0297
        297 297 141 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0297
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 39 39
        0 0 4 39 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 4 39
        141 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 39 4
        141 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2617 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 4 4
        0 0 39 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2652 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2617 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
