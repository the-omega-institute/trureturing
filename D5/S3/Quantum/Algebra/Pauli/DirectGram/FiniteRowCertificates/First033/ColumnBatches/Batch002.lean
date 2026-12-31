/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/ColumnBatches/Batch002.coefficient_1683_2275
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1683_2275 :
    rowColumnCheck integerGrams directData pair1683 2275 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair2275
      33 33 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query1683.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair2275
        1683 2275 0 0 33 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 65 65 33
        146 3 6 12 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2276 ordered_query4388
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1683_2277 :
    rowColumnCheck integerGrams directData pair1683 2277 = true := by
  apply row_decoded_column integerGrams directData pair1683 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1683 pair2277
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1683 pair2277
      33 33 66 66 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1683.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1683 pair2277
        1683 2277 0 0 33 66 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1683 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 66 66 33
        144 2 7 16 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2277 ordered_query4455
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0212 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1684_0007 :
    rowColumnCheck integerGrams directData pair1684 7 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair0007
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair0007
      33 34 0 7 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1684.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair0007
        1684 7 132 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 7 34
        160 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2211 ordered_query0503
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 0 34
        36 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2218 ordered_query0034
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 0 7 33
        36 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2278 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 7 0 33
        160 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2285 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1684_0072 :
    rowColumnCheck integerGrams directData pair1684 72 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair0072
    72 pair_query0072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair0072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair0072
      33 34 1 6 0
      0 0 0 0
      pair_query1684.permutations pair_query0072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair0072
        1684 72 132 2 4 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query0072
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 6 34
        168 2 19 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query0436
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 6 1 34
        44 3 10 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2217 ordered_query0101
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 1 6 33
        44 3 11 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2279 ordered_query0435
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 6 1 33
        168 2 11 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2284 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1684_0136 :
    rowColumnCheck integerGrams directData pair1684 136 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair0136
    136 pair_query0136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair0136
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair0136
      33 34 2 5 0
      0 0 0 0
      pair_query1684.permutations pair_query0136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair0136
        1684 136 132 2 4 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query0136
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 5 34
        40 2 19 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query0369
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 2 34
        172 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2216 ordered_query0168
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 2 5 33
        172 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2280 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 5 2 33
        40 2 11 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2283 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1684_0199 :
    rowColumnCheck integerGrams directData pair1684 199 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair0199
    199 pair_query0199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair0199
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair0199
      33 34 3 4 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1684.permutations pair_query0199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair0199
        1684 199 132 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query0199
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 4 34
        32 1 13 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 4 3 34
        164 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2215 ordered_query0235
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 3 4 33
        164 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2281 ordered_query0301
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 3 33
        32 1 14 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2282 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0563 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1684_0515 :
    rowColumnCheck integerGrams directData pair1684 515 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair0515
    515 pair_query0515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair0515
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair0515
      33 34 8 15 0
      0 0 0 0
      pair_query1684.permutations pair_query0515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair0515
        1684 515 132 2 4 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query0515
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 8 15 34
        228 3 8 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2219 ordered_query1039
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 8 34
        96 2 13 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2226 ordered_query0570
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 8 15 33
        96 2 19 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2286 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 15 8 33
        228 3 12 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2293 ordered_query0569
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1684_0572 :
    rowColumnCheck integerGrams directData pair1684 572 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair0572
    572 pair_query0572.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair0572
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair0572
      33 34 9 14 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1684.permutations pair_query0572.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair0572
        1684 572 132 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query0572
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 14 34
        236 3 10 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2220 ordered_query0972
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 14 9 34
        104 3 10 5 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2225 ordered_query0637
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 9 14 33
        104 3 13 3 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2287 ordered_query0971
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 14 9 33
        236 3 12 3 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2292 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1684_0628 :
    rowColumnCheck integerGrams directData pair1684 628 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair0628
    628 pair_query0628.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair0628
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair0628
      33 34 10 13 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1684.permutations pair_query0628.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair0628
        1684 628 132 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query0628
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 10 13 34
        108 3 10 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2221 ordered_query0905
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 13 10 34
        232 3 10 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2224 ordered_query0704
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 10 13 33
        232 3 13 3 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2288 ordered_query0904
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 13 10 33
        108 3 12 3 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2291 ordered_query0703
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0219 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1684_0683 :
    rowColumnCheck integerGrams directData pair1684 683 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair0683
    683 pair_query0683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair0683
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair0683
      33 34 11 12 0
      0 0 0 0
      pair_query1684.permutations pair_query0683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair0683
        1684 683 132 2 4 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query0683
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 12 34
        100 2 13 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2222 ordered_query0838
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 12 11 34
        224 3 8 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2223 ordered_query0771
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 11 12 33
        224 3 13 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2289 ordered_query0837
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 12 11 33
        100 2 18 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2290 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1684_1103 :
    rowColumnCheck integerGrams directData pair1684 1103 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair1103
    1103 pair_query1103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair1103
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair1103
      33 34 19 20 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1684.permutations pair_query1103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair1103
        1684 1103 132 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query1103
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 20 34
        34 1 33 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2230 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 20 19 34
        166 3 16 14 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2231 ordered_query1307
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 19 20 33
        166 3 17 15 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2297 ordered_query1373
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 19 33
        34 1 34 23 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2298 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1383 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1684_1418 :
    rowColumnCheck integerGrams directData pair1684 1418 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair1418
    1418 pair_query1418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair1418
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair1418
      33 34 26 27 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1684.permutations pair_query1418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair1418
        1684 1418 132 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query1418
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 27 34
        2 1 33 24 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2237 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 26 34
        134 3 16 14 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2238 ordered_query1776
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 26 27 33
        134 3 17 15 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2304 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 26 33
        2 1 34 23 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2305 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1383 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1684_1684 :
    rowColumnCheck integerGrams directData pair1684 1684 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair1684
    1684 pair_query1684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair1684
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair1684
      33 34 33 34 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1684.permutations pair_query1684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair1684
        1684 1684 132 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query1684
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 34 34
        0 0 33 34 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 34 33 34
        132 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2245 ordered_query2245
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 33 34 33
        132 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2311 ordered_query2311
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 33 33
        0 0 34 33 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2312 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2311 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1684_1901 :
    rowColumnCheck integerGrams directData pair1684 1901 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair1901
    1901 pair_query1901.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair1901
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair1901
      33 34 40 41 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1684.permutations pair_query1901.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair1901
        1684 1901 132 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query1901
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 40 41 34
        33 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2251 ordered_query2781
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 41 40 34
        165 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2252 ordered_query2714
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 40 41 33
        165 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2318 ordered_query2780
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 41 40 33
        33 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2319 ordered_query2713
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1684_2126 :
    rowColumnCheck integerGrams directData pair1684 2126 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair2126
    2126 pair_query2126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair2126
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair2126
      33 34 50 51 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1684.permutations pair_query2126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair2126
        1684 2126 132 2 4 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query2126
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 50 51 34
        49 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2261 ordered_query3451
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 51 50 34
        181 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2262 ordered_query3384
        mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 50 51 33
        181 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2328 ordered_query3450
        mixed_map181 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 51 50 33
        49 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2329 ordered_query3383
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1684_2251 :
    rowColumnCheck integerGrams directData pair1684 2251 = true := by
  apply row_decoded_column integerGrams directData pair1684 pair2251
    2251 pair_query2251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1684 pair2251
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1684 pair2251
      33 34 60 61 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1684.permutations pair_query2251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1684 pair2251
        1684 2251 132 2 4 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1684 pair_query2251
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 60 61 34
        48 2 4 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2271 ordered_query4121
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 61 60 34
        180 4 1 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2272 ordered_query4054
        First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 60 61 33
        180 4 2 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2338 ordered_query4120
        First066Data.first066_mixed_map180 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 61 60 33
        48 2 5 13 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2339 ordered_query4053
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0153 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1685_0011 :
    rowColumnCheck integerGrams directData pair1685 11 = true := by
  apply row_decoded_column integerGrams directData pair1685 pair0011
    11 pair_query0011.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1685 pair0011
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1685 pair0011
      33 35 0 11 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1685.permutations pair_query0011.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1685 pair0011
        1685 11 196 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1685 pair_query0011
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 11 35
        160 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2211 ordered_query0772
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 0 35
        100 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2222 ordered_query0035
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 0 11 33
        100 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2345 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 11 0 33
        160 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2356 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1685_0076 :
    rowColumnCheck integerGrams directData pair1685 76 = true := by
  apply row_decoded_column integerGrams directData pair1685 pair0076
    76 pair_query0076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1685 pair0076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1685 pair0076
      33 35 1 10 0
      0 0 0 0
      pair_query1685.permutations pair_query0076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1685 pair0076
        1685 76 196 2 4 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1685 pair_query0076
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 10 35
        168 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query0705
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 10 1 35
        108 3 10 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2221 ordered_query0102
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 1 10 33
        108 3 11 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2346 ordered_query0703
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 10 1 33
        168 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2355 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1685_0140 :
    rowColumnCheck integerGrams directData pair1685 140 = true := by
  apply row_decoded_column integerGrams directData pair1685 pair0140
    140 pair_query0140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1685 pair0140
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1685 pair0140
      33 35 2 9 0
      0 0 0 0
      pair_query1685.permutations pair_query0140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1685 pair0140
        1685 140 196 2 4 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1685 pair_query0140
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 9 35
        40 2 19 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query0638
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 2 35
        236 3 10 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2220 ordered_query0169
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 2 9 33
        236 3 11 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2347 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 9 2 33
        40 2 12 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2354 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1685_0203 :
    rowColumnCheck integerGrams directData pair1685 203 = true := by
  apply row_decoded_column integerGrams directData pair1685 pair0203
    203 pair_query0203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1685 pair0203
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1685 pair0203
      33 35 3 8 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1685.permutations pair_query0203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1685 pair0203
        1685 203 196 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1685 pair_query0203
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 8 35
        32 1 13 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 8 3 35
        228 3 8 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2219 ordered_query0236
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 3 8 33
        228 3 11 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2348 ordered_query0569
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 3 33
        32 1 15 3 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0603 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
