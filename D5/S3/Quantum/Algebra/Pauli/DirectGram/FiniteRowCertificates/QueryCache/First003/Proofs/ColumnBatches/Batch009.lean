/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch009.coefficient_0207_1105
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Entries026Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0207_1105 :
    rowColumnCheck integerGrams directData pair0207 1105 = true := by
  apply row_decoded_column integerGrams directData pair0207 pair1105
    1105 pair_query1105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair1105
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0207 pair1105
      3 12 19 22 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0207.permutations pair_query1105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0207 pair1105
        207 1105 192 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0207 pair_query1105
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 22 12
        2 1 3 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 19 12
        194 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0223 ordered_query1285
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 19 22 3
        194 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0823 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 19 3
        2 1 6 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0826 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0253 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0207_1420 :
    rowColumnCheck integerGrams directData pair0207 1420 = true := by
  apply row_decoded_column integerGrams directData pair0207 pair1420
    1420 pair_query1420.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair1420
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0207 pair1420
      3 12 26 29 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0207.permutations pair_query1420.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0207 pair1420
        207 1420 192 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0207 pair_query1420
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 29 12
        34 1 3 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 29 26 12
        226 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0230 ordered_query1754
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 26 29 3
        226 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0830 ordered_query1946
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 26 3
        34 1 6 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0833 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0253 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0207_1686 :
    rowColumnCheck integerGrams directData pair0207 1686 = true := by
  apply row_decoded_column integerGrams directData pair0207 pair1686
    1686 pair_query1686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair1686
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0207 pair1686
      3 12 33 36 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0207.permutations pair_query1686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0207 pair1686
        207 1686 192 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0207 pair_query1686
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 36 12
        32 1 3 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 36 33 12
        224 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0237 ordered_query2223
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 33 36 3
        224 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0837 ordered_query2415
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 33 3
        32 1 6 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0840 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0253 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0207_1903 :
    rowColumnCheck integerGrams directData pair0207 1903 = true := by
  apply row_decoded_column integerGrams directData pair0207 pair1903
    1903 pair_query1903.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair1903
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0207 pair1903
      3 12 40 43 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0207.permutations pair_query1903.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0207 pair1903
        207 1903 192 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0207 pair_query1903
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 43 12
        1 1 3 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 40 12
        193 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0244 ordered_query2692
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 40 43 3
        193 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0844 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 40 3
        1 1 6 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0847 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0253 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0207_2128 :
    rowColumnCheck integerGrams directData pair0207 2128 = true := by
  apply row_decoded_column integerGrams directData pair0207 pair2128
    2128 pair_query2128.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair2128
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0207 pair2128
      3 12 50 53 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0207.permutations pair_query2128.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0207 pair2128
        207 2128 192 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0207 pair_query2128
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 53 12
        17 1 3 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 50 12
        209 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0254 ordered_query3362
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 50 53 3
        209 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0854 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 50 3
        17 1 6 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0857 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0253 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0207_2253 :
    rowColumnCheck integerGrams directData pair0207 2253 = true := by
  apply row_decoded_column integerGrams directData pair0207 pair2253
    2253 pair_query2253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0207 pair2253
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0207 pair2253
      3 12 60 63 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0207.permutations pair_query2253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0207 pair2253
        207 2253 192 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0207 pair_query2253
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 63 12
        16 1 3 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 60 12
        208 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0264 ordered_query4032
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 60 63 3
        208 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0864 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 60 3
        16 1 6 13 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0867 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0253 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0208_0014 :
    rowColumnCheck integerGrams directData pair0208 14 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair0014
    14 pair_query0014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0014
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair0014
      3 13 0 14 0
      0 0 0 0
      pair_query0208.permutations pair_query0014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair0014
        208 14 200 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0014
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 14 13
        128 1 10 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 0 13
        72 2 9 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 14 3
        72 2 17 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0871 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 0 3
        128 1 33 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0885 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1320 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0208_0081 :
    rowColumnCheck integerGrams directData pair0208 81 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair0081
    81 pair_query0081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0081
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair0081
      3 13 1 15 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0208.permutations pair_query0081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair0081
        208 81 200 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0081
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 15 13
        136 1 30 33 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0202 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 1 13
        64 1 3 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 15 3
        64 1 11 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0872 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 1 3
        136 1 23 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0886 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0940 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0208_0143 :
    rowColumnCheck integerGrams directData pair0208 143 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair0143
    143 pair_query0143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0143
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair0143
      3 13 2 12 0
      0 0 0 0
      pair_query0208.permutations pair_query0143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair0143
        208 143 200 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0143
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 12 13
        8 1 30 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 2 13
        192 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 12 3
        192 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 2 3
        8 1 13 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0883 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0540 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0208_0208 :
    rowColumnCheck integerGrams directData pair0208 208 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair0208
    208 pair_query0208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0208
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair0208
      3 13 3 13 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0208.permutations pair_query0208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair0208
        208 208 200 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0208
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 13 13
        0 0 3 13 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 3 13
        200 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query0214
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 3 13 3
        200 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0874 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 3 3
        0 0 13 3 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0884 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0874 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0208_0268 :
    rowColumnCheck integerGrams directData pair0208 268 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair0268
    268 pair_query0268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0268
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair0268
      3 13 4 10 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0208.permutations pair_query0268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair0268
        208 268 200 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0268
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 10 13
        132 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query0683
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 4 13
        76 2 9 20 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0211 ordered_query0281
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 4 10 3
        76 2 25 18 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0875 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 10 4 3
        132 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0881 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0208_0331 :
    rowColumnCheck integerGrams directData pair0208 331 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair0331
    331 pair_query0331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0331
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair0331
      3 13 5 11 0
      0 0 0 0
      pair_query0208.permutations pair_query0331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair0331
        208 331 200 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0331
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 11 13
        140 2 9 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query0750
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 5 13
        68 1 3 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 11 3
        68 1 31 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0876 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 11 5 3
        140 2 26 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0882 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0208_0389 :
    rowColumnCheck integerGrams directData pair0208 389 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair0389
    389 pair_query0389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0389
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair0389
      3 13 6 8 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0208.permutations pair_query0389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair0389
        208 389 200 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0389
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 8 13
        12 2 9 20 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0207 ordered_query0549
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 6 13
        196 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0209 ordered_query0415
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 6 8 3
        196 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0877 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 8 6 3
        12 2 25 18 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0879 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0208_0450 :
    rowColumnCheck integerGrams directData pair0208 450 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair0450
    450 pair_query0450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair0450
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair0450
      3 13 7 9 0
      0 0 0 0
      pair_query0208.permutations pair_query0450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair0450
        208 450 200 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query0450
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 9 13
        4 1 3 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 7 13
        204 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query0482
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 7 9 3
        204 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0878 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 7 3
        4 1 31 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0880 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1253 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0208_1057 :
    rowColumnCheck integerGrams directData pair0208 1057 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair1057
    1057 pair_query1057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair1057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair1057
      3 13 18 22 0
      0 0 0 0
      pair_query0208.permutations pair_query1057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair1057
        208 1057 200 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query1057
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 22 13
        10 2 9 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query1487
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 22 18 13
        194 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0223 ordered_query1219
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 18 22 3
        194 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0889 ordered_query1477
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 22 18 3
        10 2 4 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0893 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0208_1379 :
    rowColumnCheck integerGrams directData pair0208 1379 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair1379
    1379 pair_query1379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair1379
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair1379
      3 13 25 29 0
      0 0 0 0
      pair_query0208.permutations pair_query1379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair1379
        208 1379 200 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query1379
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 29 13
        42 2 9 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0226 ordered_query1956
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 29 25 13
        226 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0230 ordered_query1688
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 25 29 3
        226 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0896 ordered_query1946
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 29 25 3
        42 2 4 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0900 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0208_1652 :
    rowColumnCheck integerGrams directData pair0208 1652 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair1652
    1652 pair_query1652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair1652
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair1652
      3 13 32 36 0
      0 0 0 0
      pair_query0208.permutations pair_query1652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair1652
        208 1652 200 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query1652
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 36 13
        40 2 9 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0233 ordered_query2425
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 36 32 13
        224 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0237 ordered_query2157
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 32 36 3
        224 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0903 ordered_query2415
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 36 32 3
        40 2 4 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0907 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0208_1876 :
    rowColumnCheck integerGrams directData pair0208 1876 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair1876
    1876 pair_query1876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair1876
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair1876
      3 13 39 43 0
      0 0 0 0
      pair_query0208.permutations pair_query1876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair1876
        208 1876 200 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query1876
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 43 13
        9 2 9 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query2894
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 39 13
        193 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0244 ordered_query2626
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 39 43 3
        193 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0910 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 43 39 3
        9 2 4 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0914 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0208_2111 :
    rowColumnCheck integerGrams directData pair0208 2111 = true := by
  apply row_decoded_column integerGrams directData pair0208 pair2111
    2111 pair_query2111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0208 pair2111
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0208 pair2111
      3 13 49 53 0
      0 0 0 0
      pair_query0208.permutations pair_query2111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0208 pair2111
        208 2111 200 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0208 pair_query2111
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 53 13
        25 2 9 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0250 ordered_query3564
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 49 13
        209 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query3296
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 49 53 3
        209 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0920 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 53 49 3
        25 2 4 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0924 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0130 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
