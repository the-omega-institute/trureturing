/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch027
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch027.coefficient_0168_0168
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0168_0168 :
    rowColumnCheck integerGrams directData pair0168 168 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0168
    168 pair_query0168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0168
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0168
      2 37 2 37 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0168.permutations pair_query0168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0168
        168 168 137 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0168
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 37 37
        0 0 2 37 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 2 37
        137 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 37 2
        137 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 2 2
        0 0 37 2 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query2516 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2481 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0168_0233 :
    rowColumnCheck integerGrams directData pair0168 233 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0233
    233 pair_query0233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0233
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0233
      2 37 3 38 0
      0 0 0 0
      pair_query0168.permutations pair_query0233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0233
        168 233 137 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0233
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 38 37
        8 1 20 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 3 37
        129 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 38 2
        129 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 3 2
        8 1 7 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0310 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0168_0422 :
    rowColumnCheck integerGrams directData pair0168 422 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0422
    422 pair_query0422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0422
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0422
      2 37 6 41 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query0422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0422
        168 422 137 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0422
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 41 37
        4 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 6 37
        141 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 41 2
        141 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2485 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 6 2
        4 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_0657 :
    rowColumnCheck integerGrams directData pair0168 657 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0657
    657 pair_query0657.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0657
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0657
      2 37 10 42 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query0657.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0657
        168 657 137 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0657
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 42 37
        68 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 10 37
        205 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 42 2
        205 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2489 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 10 2
        68 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_0876 :
    rowColumnCheck integerGrams directData pair0168 876 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0876
    876 pair_query0876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0876
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0876
      2 37 14 43 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query0876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0876
        168 876 137 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0876
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 43 37
        64 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 14 37
        201 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0177 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 43 2
        201 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2493 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 14 2
        64 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_1079 :
    rowColumnCheck integerGrams directData pair0168 1079 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair1079
    1079 pair_query1079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1079
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair1079
      2 37 18 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query1079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair1079
        168 1079 137 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query1079
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 44 37
        2 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 18 37
        139 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0178 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 44 2
        139 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2497 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 18 2
        2 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_1395 :
    rowColumnCheck integerGrams directData pair0168 1395 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair1395
    1395 pair_query1395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1395
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair1395
      2 37 25 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query1395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair1395
        168 1395 137 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query1395
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 45 37
        34 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 25 37
        171 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0179 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 45 2
        171 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2504 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 25 2
        34 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_1662 :
    rowColumnCheck integerGrams directData pair0168 1662 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair1662
    1662 pair_query1662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1662
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair1662
      2 37 32 46 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query1662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair1662
        168 1662 137 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query1662
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 46 37
        32 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 32 37
        169 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 46 2
        169 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2511 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 32 2
        32 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_2080 :
    rowColumnCheck integerGrams directData pair0168 2080 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair2080
    2080 pair_query2080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2080
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair2080
      2 37 47 59 0
      0 0 0 0
      pair_query0168.permutations pair_query2080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair2080
        168 2080 137 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2080
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 59 37
        153 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 47 37
        16 1 2 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 59 2
        16 1 30 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 47 2
        153 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0168_2100 :
    rowColumnCheck integerGrams directData pair0168 2100 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair2100
    2100 pair_query2100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2100
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair2100
      2 37 48 60 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0168.permutations pair_query2100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair2100
        168 2100 137 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2100
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 60 37
        145 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 48 37
        24 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 60 2
        24 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 48 2
        145 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0168_2115 :
    rowColumnCheck integerGrams directData pair0168 2115 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair2115
    2115 pair_query2115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2115
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair2115
      2 37 49 57 0
      0 0 0 0
      pair_query0168.permutations pair_query2115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair2115
        168 2115 137 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2115
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 57 37
        17 1 2 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 49 37
        152 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 57 2
        152 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 49 2
        17 1 20 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0812 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0168_2133 :
    rowColumnCheck integerGrams directData pair0168 2133 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair2133
    2133 pair_query2133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2133
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair2133
      2 37 50 58 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0168.permutations pair_query2133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair2133
        168 2133 137 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2133
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 58 37
        25 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0184 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 50 37
        144 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0192 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 58 2
        144 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2529 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 50 2
        25 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2537 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0169_0040 :
    rowColumnCheck integerGrams directData pair0169 40 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0040
    40 pair_query0040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0040
      2 38 0 40 0
      0 0 0 0
      pair_query0169.permutations pair_query0040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0040
        169 40 129 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0040
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 40 38
        136 1 10 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 0 38
        9 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 40 2
        9 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2546 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 0 2
        136 1 27 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_0105 :
    rowColumnCheck integerGrams directData pair0169 105 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0105
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0105
      2 38 1 39 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0169.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0105
        169 105 129 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 39 38
        128 1 20 27 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 1 38
        1 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 39 2
        1 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 1 2
        128 1 37 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2585 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0169_0169 :
    rowColumnCheck integerGrams directData pair0169 169 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0169
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0169
      2 38 2 38 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0169.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0169
        169 169 129 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 38 38
        0 0 2 38 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 2 38
        129 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 38 2
        129 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 2 2
        0 0 38 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2584 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2548 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0169_0232 :
    rowColumnCheck integerGrams directData pair0169 232 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0232
      2 38 3 37 0
      0 0 0 0
      pair_query0169.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0232
        169 232 129 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 37 38
        8 1 20 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 3 38
        137 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 37 2
        137 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 3 2
        8 1 17 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_0482 :
    rowColumnCheck integerGrams directData pair0169 482 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0482
    482 pair_query0482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0482
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0482
      2 38 7 41 0
      0 0 0 0
      pair_query0169.permutations pair_query0482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0482
        169 482 129 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0482
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 41 38
        12 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query2785
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 7 38
        141 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 41 2
        141 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 41 7 2
        12 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2587 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_0713 :
    rowColumnCheck integerGrams directData pair0169 713 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0713
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0713
      2 38 11 42 0
      0 0 0 0
      pair_query0169.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0713
        169 713 129 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 42 38
        76 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 11 38
        205 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 42 2
        205 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2557 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 11 2
        76 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2588 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_0928 :
    rowColumnCheck integerGrams directData pair0169 928 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0928
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0928
      2 38 15 43 0
      0 0 0 0
      pair_query0169.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0928
        169 928 129 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 43 38
        72 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query2919
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 15 38
        201 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 43 2
        201 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 43 15 2
        72 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2589 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
