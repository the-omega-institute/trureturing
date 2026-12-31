/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch002.coefficient_0133_2275
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0133_2275 :
    rowColumnCheck integerGrams directData pair0133 2275 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair2275
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair2275
      2 2 65 65 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0133.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair2275
        133 2275 0 0 2 65 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 65 2
        186 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0199 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0133_2277 :
    rowColumnCheck integerGrams directData pair0133 2277 = true := by
  apply row_decoded_column integerGrams directData pair0133 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0133 pair2277
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0133 pair2277
      2 2 66 66 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0133.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0133 pair2277
        133 2277 0 0 2 66 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0133 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 66 2
        184 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0200 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0134_0001 :
    rowColumnCheck integerGrams directData pair0134 1 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0001
      2 3 0 1 0
      0 0 0 0
      pair_query0134.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0001
        134 1 8 1 10 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 1 3
        136 1 10 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query0070
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 0 3
        128 1 20 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query0003
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0800 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 0 1 2
        128 1 10 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0201 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 1 0 2
        136 1 30 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0202 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1200 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_0134 :
    rowColumnCheck integerGrams directData pair0134 134 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0134
    23865452385123749400000000000 16 4
    (34602567905933968974342489180 + (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0134
      2 3 2 3 34602567905933968974342489180
      38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080
      pair_query0134.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0134
        134 134 8 1 10 10 20
        1 1 34602567905933968974342489180 34602567905933968974342489180
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 3 3
        0 0 2 3 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 2 3
        8 1 20 20 40
        1 1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query0137
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 2 3 2
        8 1 30 30 40
        1 1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query0203 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 2 2
        0 0 3 2 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query0204 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0203 (by decide +kernel))
  · exact scalar047_04

theorem coefficient_0134_0263 :
    rowColumnCheck integerGrams directData pair0134 263 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0263
      2 3 4 5 0
      0 0 0 0
      pair_query0134.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0263
        134 263 8 1 10 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 5 3
        140 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query0338
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 4 3
        132 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query0271
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 4 5 2
        132 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0205 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 5 4 2
        140 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0206 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_0388 :
    rowColumnCheck integerGrams directData pair0134 388 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0388
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0388
      2 3 6 7 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0388
        134 388 8 1 10 11 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 7 3
        4 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0140 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 6 3
        12 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0141 ordered_query0405
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 6 7 2
        12 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0207 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 6 2
        4 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0208 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0134_0509 :
    rowColumnCheck integerGrams directData pair0134 509 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0509
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0509
      2 3 8 9 0
      0 0 0 0
      pair_query0134.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0509
        134 509 8 1 10 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 9 3
        204 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query0606
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 8 3
        196 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query0539
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 8 9 2
        196 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0209 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 9 8 2
        204 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0210 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_0626 :
    rowColumnCheck integerGrams directData pair0134 626 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0626
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0626
      2 3 10 11 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0626
        134 626 8 1 10 12 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 11 3
        68 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0144 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 10 3
        76 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0145 ordered_query0673
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 10 11 2
        76 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0211 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 10 2
        68 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0212 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0134_0739 :
    rowColumnCheck integerGrams directData pair0134 739 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0739
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0739
      2 3 12 13 0
      0 0 0 0
      pair_query0134.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0739
        134 739 8 1 10 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 13 3
        200 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 12 3
        192 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 13 2
        192 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 12 2
        200 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_0848 :
    rowColumnCheck integerGrams directData pair0134 848 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0848
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0848
      2 3 14 15 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0848
        134 848 8 1 10 13 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 15 3
        64 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 14 3
        72 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0149 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 15 2
        72 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0215 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 14 2
        64 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0216 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0134_0953 :
    rowColumnCheck integerGrams directData pair0134 953 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair0953
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair0953
      2 3 16 17 0
      0 0 0 0
      pair_query0134.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair0953
        134 953 8 1 10 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 17 3
        138 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 16 3
        130 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 17 2
        130 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 16 2
        138 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_1054 :
    rowColumnCheck integerGrams directData pair0134 1054 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair1054
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair1054
      2 3 18 19 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair1054
        134 1054 8 1 10 14 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 19 3
        2 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 18 3
        10 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0153 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 19 2
        10 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0219 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 18 2
        2 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0220 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0134_1289 :
    rowColumnCheck integerGrams directData pair0134 1289 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair1289
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair1289
      2 3 23 24 0
      0 0 0 0
      pair_query0134.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair1289
        134 1289 8 1 10 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 24 3
        170 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query1611
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 23 3
        162 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query1544
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 23 24 2
        162 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0224 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 24 23 2
        170 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0225 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_1376 :
    rowColumnCheck integerGrams directData pair0134 1376 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair1376
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair1376
      2 3 25 26 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair1376
        134 1376 8 1 10 15 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 26 3
        34 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 25 3
        42 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0160 ordered_query1678
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 25 26 2
        42 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0226 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 25 2
        34 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0227 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0134_1576 :
    rowColumnCheck integerGrams directData pair0134 1576 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair1576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair1576
      2 3 30 31 0
      0 0 0 0
      pair_query0134.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair1576
        134 1576 8 1 10 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 31 3
        168 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query2080
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 30 3
        160 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query2013
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 30 31 2
        160 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0231 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 31 30 2
        168 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0232 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_1649 :
    rowColumnCheck integerGrams directData pair0134 1649 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair1649
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair1649
      2 3 32 33 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair1649
        134 1649 8 1 10 16 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 33 3
        32 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0166 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 32 3
        40 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0167 ordered_query2147
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 32 33 2
        40 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0233 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 32 2
        32 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0234 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0134_1814 :
    rowColumnCheck integerGrams directData pair0134 1814 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair1814
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair1814
      2 3 37 38 0
      0 0 0 0
      pair_query0134.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair1814
        134 1814 8 1 10 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 38 3
        137 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 37 3
        129 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 38 2
        129 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 37 2
        137 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_1873 :
    rowColumnCheck integerGrams directData pair0134 1873 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair1873
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair1873
      2 3 39 40 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair1873
        134 1873 8 1 10 17 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 40 3
        1 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0173 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 39 3
        9 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0174 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 40 2
        9 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0240 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 39 2
        1 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0241 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0134_2069 :
    rowColumnCheck integerGrams directData pair0134 2069 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair2069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair2069
      2 3 47 48 0
      0 0 0 0
      pair_query0134.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair2069
        134 2069 8 1 10 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 48 3
        153 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3219
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 47 3
        145 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query3152
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 47 48 2
        145 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0248 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 48 47 2
        153 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0249 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0134_2108 :
    rowColumnCheck integerGrams directData pair0134 2108 = true := by
  apply row_decoded_column integerGrams directData pair0134 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0134 pair2108
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0134 pair2108
      2 3 49 50 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0134.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0134 pair2108
        134 2108 8 1 10 18 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0134 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 50 3
        17 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 49 3
        25 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0184 ordered_query3286
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 49 50 2
        25 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0250 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 49 2
        17 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0251 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
