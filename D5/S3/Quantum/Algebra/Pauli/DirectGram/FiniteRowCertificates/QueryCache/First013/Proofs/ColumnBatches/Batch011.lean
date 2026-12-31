/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch011
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/ColumnBatches/Batch011.coefficient_0808_1161
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0808_1161 :
    rowColumnCheck integerGrams directData pair0808 1161 = true := by
  apply row_decoded_column integerGrams directData pair0808 pair1161
    1161 pair_query1161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0808 pair1161
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0808 pair1161
      13 28 20 31 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0808.permutations pair_query1161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0808 pair1161
        808 1161 46 3 6 8 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0808 pair_query1161
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 20 31 28
        78 3 6 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0891 ordered_query2105
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 31 20 28
        96 2 2 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0902 ordered_query1368
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 20 31 13
        96 2 22 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1896 ordered_query2090
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 31 20 13
        78 3 15 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1907 ordered_query1353
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0809_0024 :
    rowColumnCheck integerGrams directData pair0809 24 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair0024
    24 pair_query0024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0024
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair0024
      13 29 0 24 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0809.permutations pair_query0024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair0024
        809 24 42 2 4 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0024
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 24 29
        72 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0871 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 24 0 29
        98 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0895 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 24 13
        98 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1943 ordered_query1621
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 0 13
        72 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1967 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0809_0089 :
    rowColumnCheck integerGrams directData pair0809 89 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair0089
    89 pair_query0089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0089
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair0089
      13 29 1 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0809.permutations pair_query0089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair0089
        809 89 42 2 4 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0089
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 23 29
        64 1 11 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0872 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 23 1 29
        106 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0894 ordered_query0096
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 1 23 13
        106 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1944 ordered_query1554
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 1 13
        64 1 15 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0601 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0809_0157 :
    rowColumnCheck integerGrams directData pair0809 157 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair0157
    157 pair_query0157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair0157
      13 29 2 26 0
      0 0 0 0
      pair_query0809.permutations pair_query0157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair0157
        809 157 42 2 4 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0157
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 26 29
        192 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 26 2 29
        234 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0897 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 26 13
        234 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1945 ordered_query1755
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 2 13
        192 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1969 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0809_0220 :
    rowColumnCheck integerGrams directData pair0809 220 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair0220
    220 pair_query0220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0220
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair0220
      13 29 3 25 0
      0 0 0 0
      pair_query0809.permutations pair_query0220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair0220
        809 220 42 2 4 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0220
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 3 25 29
        200 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0874 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 25 3 29
        226 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0896 ordered_query0230
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 3 25 13
        226 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1946 ordered_query1688
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 3 13
        200 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1968 ordered_query0214
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0809_0347 :
    rowColumnCheck integerGrams directData pair0809 347 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair0347
    347 pair_query0347.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0347
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair0347
      13 29 5 27 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0809.permutations pair_query0347.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair0347
        809 347 42 2 4 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0347
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 27 29
        68 1 31 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0876 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 27 5 29
        110 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0898 ordered_query0364
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 5 27 13
        110 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1948 ordered_query1822
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 5 13
        68 1 35 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1970 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1421 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0809_0586 :
    rowColumnCheck integerGrams directData pair0809 586 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair0586
    586 pair_query0586.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0586
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair0586
      13 29 9 28 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0809.permutations pair_query0586.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair0586
        809 586 42 2 4 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0586
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 28 29
        4 1 31 25 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0880 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 28 9 29
        46 3 6 5 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0899 ordered_query0632
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 9 28 13
        46 3 13 12 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1952 ordered_query1889
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 9 13
        4 1 35 21 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1971 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1421 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0809_0809 :
    rowColumnCheck integerGrams directData pair0809 809 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair0809
    809 pair_query0809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0809
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair0809
      13 29 13 29 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0809.permutations pair_query0809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair0809
        809 809 42 2 4 4 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0809
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 29 29
        0 0 13 29 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0884 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 29 13 29
        42 2 4 4 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0900 ordered_query0900
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 13 29 13
        42 2 13 13 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1956 ordered_query1956
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 13 13
        0 0 29 13 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1956 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0809_0967 :
    rowColumnCheck integerGrams directData pair0809 967 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair0967
    967 pair_query0967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair0967
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair0967
      13 29 16 31 0
      0 0 0 0
      pair_query0809.permutations pair_query0967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair0967
        809 967 42 2 4 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query0967
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 16 31 29
        74 3 2 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0887 ordered_query2106
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 31 16 29
        96 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0902 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 31 13
        96 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query2090
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 31 16 13
        74 3 15 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1974 ordered_query1085
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0809_1016 :
    rowColumnCheck integerGrams directData pair0809 1016 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair1016
    1016 pair_query1016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair1016
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair1016
      13 29 17 30 0
      0 0 0 0
      pair_query0809.permutations pair_query1016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair1016
        809 1016 42 2 4 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query1016
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 17 30 29
        66 2 2 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0888 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 30 17 29
        104 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0901 ordered_query1168
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 17 30 13
        104 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1960 ordered_query2023
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 17 13
        66 2 21 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1973 ordered_query1152
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0809_1068 :
    rowColumnCheck integerGrams directData pair0809 1068 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair1068
    1068 pair_query1068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair1068
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair1068
      13 29 18 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0809.permutations pair_query1068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair1068
        809 1068 42 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query1068
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 18 33 29
        194 3 4 16 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0889 ordered_query2240
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 33 18 29
        232 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0904 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 33 13
        232 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1961 ordered_query2224
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 33 18 13
        194 3 15 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1976 ordered_query1219
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0809_1115 :
    rowColumnCheck integerGrams directData pair0809 1115 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair1115
    1115 pair_query1115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair1115
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair1115
      13 29 19 32 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0809.permutations pair_query1115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair1115
        809 1115 42 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query1115
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 19 32 29
        202 3 3 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0890 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 32 19 29
        224 3 4 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0903 ordered_query1302
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 19 32 13
        224 3 15 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1962 ordered_query2157
        mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 19 13
        202 3 15 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1975 ordered_query1286
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0809_1850 :
    rowColumnCheck integerGrams directData pair0809 1850 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair1850
    1850 pair_query1850.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair1850
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair1850
      13 29 38 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0809.permutations pair_query1850.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair1850
        809 1850 42 2 4 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query1850
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 38 45 29
        65 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0909 ordered_query3044
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 45 38 29
        107 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0916 ordered_query2575
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 38 45 13
        107 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1981 ordered_query3028
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 45 38 13
        65 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1988 ordered_query2559
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0809_2095 :
    rowColumnCheck integerGrams directData pair0809 2095 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair2095
    2095 pair_query2095.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair2095
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair2095
      13 29 48 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0809.permutations pair_query2095.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair2095
        809 2095 42 2 4 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query2095
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 48 55 29
        81 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0919 ordered_query3714
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 55 48 29
        123 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0926 ordered_query3245
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 48 55 13
        123 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1991 ordered_query3698
        mixed_map123 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 55 48 13
        81 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1998 ordered_query3229
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0809_2240 :
    rowColumnCheck integerGrams directData pair0809 2240 = true := by
  apply row_decoded_column integerGrams directData pair0809 pair2240
    2240 pair_query2240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0809 pair2240
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0809 pair2240
      13 29 58 65 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0809.permutations pair_query2240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0809 pair2240
        809 2240 42 2 4 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0809 pair_query2240
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 58 65 29
        80 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0929 ordered_query4384
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 65 58 29
        122 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0936 ordered_query3915
        mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 58 65 13
        122 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2001 ordered_query4368
        mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 65 58 13
        80 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2008 ordered_query3899
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0810_0102 :
    rowColumnCheck integerGrams directData pair0810 102 = true := by
  apply row_decoded_column integerGrams directData pair0810 pair0102
    102 pair_query0102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0102
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0810 pair0102
      13 30 1 36 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0810.permutations pair_query0102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0810 pair0102
        810 102 104 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0102
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 36 30
        64 1 11 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0872 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0456 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 36 1 30
        40 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0907 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 36 13
        40 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2011 ordered_query2425
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 1 13
        64 1 6 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0241 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0810_0355 :
    rowColumnCheck integerGrams directData pair0810 355 = true := by
  apply row_decoded_column integerGrams directData pair0810 pair0355
    355 pair_query0355.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0355
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0810 pair0355
      13 30 5 35 0
      0 0 0 0
      pair_query0810.permutations pair_query0355.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0810 pair0355
        810 355 104 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0355
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 35 30
        68 1 31 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0876 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 35 5 30
        44 3 6 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0906 ordered_query0365
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 5 35 13
        44 3 7 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2015 ordered_query2358
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 5 13
        68 1 6 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0261 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0810_0592 :
    rowColumnCheck integerGrams directData pair0810 592 = true := by
  apply row_decoded_column integerGrams directData pair0810 pair0592
    592 pair_query0592.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0592
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0810 pair0592
      13 30 9 34 0
      0 0 0 0
      pair_query0810.permutations pair_query0592.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0810 pair0592
        810 592 104 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0592
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 34 30
        4 1 31 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0880 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 34 9 30
        108 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0905 ordered_query0633
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 9 34 13
        108 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2019 ordered_query2291
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 9 13
        4 1 6 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0261 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0810_0757 :
    rowColumnCheck integerGrams directData pair0810 757 = true := by
  apply row_decoded_column integerGrams directData pair0810 pair0757
    757 pair_query0757.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0810 pair0757
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0810 pair0757
      13 30 12 31 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0810.permutations pair_query0757.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0810 pair0757
        810 757 104 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0810 pair_query0757
        holo_map104 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 31 30
        8 1 13 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0883 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 31 12 30
        96 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0902 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 31 13
        96 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2022 ordered_query2090
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 12 13
        8 1 6 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0243 (by decide +kernel))
  · exact scalar036_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
